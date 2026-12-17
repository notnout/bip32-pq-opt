//! 3-Bit Packed SHA-512 & SHA-256 Virtual Bit-GKR Gadgets & Schedule over KoalaBear `F_p`!
//!
//! Replaces 8-bit Sparse-Base4 SHA-512/SHA-256 lookup gadgets (~346K priv vars + 74K table rows +
//! 175K lookups + 15K R1CS constraints) with **3-bit packed limbs (`x ∈ [0..7]`)** + **2-Layer Parallel
//! Virtual Bit-GKR**:
//!   - **Layer 1 (Sumcheck A, `2,048 × 64 = 2^17`):** Evaluates ALL 22 SHA-512 compressions (1,760 rounds
//!     + 1,408 W-schedule steps) and ALL 2 SHA-256 compressions (128 rounds + 96 W-schedule steps) in ONE
//!     unified Gruen `eq`-factored degree-3/4 sumcheck with exact `24 + 24 + 16` (SHA-512) and `24 + 8`
//!     (SHA-256) bit-weight alignment (`lcm(3, 8) = 24` -> carry-free 1-constraint byte bridges!).
//!   - **Layer 2 (Sumcheck B, `2^17 = 131,072`):** Unpacks every 3-bit limb `x ∈ [0..7]` into its virtual
//!     bits `(b0, b1, b2)` via exact KoalaBear Lagrange polynomials `b1(x), b2(x), b0(x) = x - 2*b1 - 4*b2`,
//!     simultaneously enforces `range8(x) = ∏_{v=0}^7 (x - v) = 0` on ALL limbs & 3-bit carries, AND
//!     enforces top-limb bit truncation (`x < 2` for SHA-512 bit 63, `x < 4` for SHA-256 bits 30..31)!
//!   - **Perfect HVZK:** 7 R1CS-verified `Fp` blinding rows at `r = 2,041..2,047, k = 0` make all 18
//!     bit-stream MLE evaluations surjective `Fp^7 -> G` (`Uniform(G)`), while 128+ fresh random 3-bit
//!     limbs in the unused tail of `D` statistically blind `x(r_d)` to `< 2^{-198}`!

use crate::gadget_secp256k1::enforce_byte;
use crate::koala::{ExtField, Fp};
use crate::r1cs::{ConstraintSystem, LinearComb, LookupTable, Var};

/// Exact KoalaBear Lagrange coefficients for `b1(x) = (x >> 1) & 1` on `x ∈ 0..8`.
pub const B1_COEFFS: [u32; 8] = [
    0, 913159900, 1550680791, 911468866, 1657216113, 414304029, 2118869175, 957126858,
];

/// Exact KoalaBear Lagrange coefficients for `b2(x) = (x >> 2) & 1` on `x ∈ 0..8`.
pub const B2_COEFFS: [u32; 8] = [
    0, 1303789407, 1805181852, 917387481, 1361284670, 1236993456, 29593145, 1868595721,
];

/// Exact KoalaBear expanded coefficients for `range8(x) = ∏_{v=0}^7 (x - v)`.
pub const R8_COEFFS: [u32; 9] = [
    0, 2130701393, 13068, 2130693301, 6769, 2130704473, 322, 2130706405, 1,
];

/// Number of Sumcheck A bit columns (`2^6 = 64`).
pub const BITGKR_LOG_K: usize = 6;
pub const BITGKR_N_BITS: usize = 1 << BITGKR_LOG_K;
/// Number of bit streams reduced by Sumcheck A (`e,f,g,e14,e18,e41, a,b,c,a28,a34,a39, w15_{1,8,7}, w2_{19,61,6}`).
pub const BITGKR_NUM_STREAMS: usize = 18;
/// Number of R1CS-verified `Fp` blinding rows at the end of Sumcheck A (`Fp^7 -> Fp^6` surjective!).
pub const BITGKR_BLIND_ROWS: usize = 7;
/// Number of fresh random 3-bit limbs placed in the tail of `D` (`128 * 3 = 384` bits >> `186`b `Fp6`).
pub const BITGKR_D_BLIND_LEN: usize = 128;

#[inline]
pub fn eval_b1_fp(x: Fp) -> Fp {
    let mut acc = Fp::new(B1_COEFFS[7]);
    for i in (1..7).rev() {
        acc = acc * x + Fp::new(B1_COEFFS[i]);
    }
    acc * x
}

#[inline]
pub fn eval_b2_fp(x: Fp) -> Fp {
    let mut acc = Fp::new(B2_COEFFS[7]);
    for i in (1..7).rev() {
        acc = acc * x + Fp::new(B2_COEFFS[i]);
    }
    acc * x
}

#[inline]
pub fn eval_r8_fp(x: Fp) -> Fp {
    // Factored product is faster & identical to `R8_COEFFS`: x(x-1)(x-2)(x-3)(x-4)(x-5)(x-6)(x-7)
    let x1 = x - Fp::ONE;
    let x2 = x - Fp::TWO;
    let x3 = x - Fp::new(3);
    let x4 = x - Fp::new(4);
    let x5 = x - Fp::new(5);
    let x6 = x - Fp::new(6);
    let x7 = x - Fp::new(7);
    ((x * x1) * (x2 * x3)) * ((x4 * x5) * (x6 * x7))
}

#[inline]
pub fn eval_b1_ext<E: ExtField>(x: E) -> E {
    let mut acc = E::from_fp(Fp::new(B1_COEFFS[7]));
    for i in (1..7).rev() {
        acc = acc * x + E::from_fp(Fp::new(B1_COEFFS[i]));
    }
    acc * x
}

#[inline]
pub fn eval_b2_ext<E: ExtField>(x: E) -> E {
    let mut acc = E::from_fp(Fp::new(B2_COEFFS[7]));
    for i in (1..7).rev() {
        acc = acc * x + E::from_fp(Fp::new(B2_COEFFS[i]));
    }
    acc * x
}

#[inline]
pub fn eval_r8_ext<E: ExtField>(x: E) -> E {
    let x1 = x - E::ONE;
    let x2 = x - E::from_fp(Fp::TWO);
    let x3 = x - E::from_fp(Fp::new(3));
    let x4 = x - E::from_fp(Fp::new(4));
    let x5 = x - E::from_fp(Fp::new(5));
    let x6 = x - E::from_fp(Fp::new(6));
    let x7 = x - E::from_fp(Fp::new(7));
    ((x * x1) * (x2 * x3)) * ((x4 * x5) * (x6 * x7))
}

/// Exact arithmetic 3-way XOR on bits `{0, 1}`: `x + y + z - 2(xy + xz + yz) + 4xyz`.
#[inline]
pub fn gate_xor3_fp(x: Fp, y: Fp, z: Fp) -> Fp {
    let xy = x * y;
    let s2 = x + y - (xy + xy);
    let s2z = s2 * z;
    s2 + z - (s2z + s2z)
}

#[inline]
pub fn gate_xor3_ext<E: ExtField>(x: E, y: E, z: E) -> E {
    let xy = x * y;
    let s2 = x + y - (xy + xy);
    let s2z = s2 * z;
    s2 + z - (s2z + s2z)
}

/// Exact arithmetic Choose `Ch(e, f, g) = g + e * (f - g)`.
#[inline]
pub fn gate_ch_fp(e: Fp, f: Fp, g: Fp) -> Fp {
    g + e * (f - g)
}

#[inline]
pub fn gate_ch_ext<E: ExtField>(e: E, f: E, g: E) -> E {
    g + e * (f - g)
}

/// Exact arithmetic Majority `Maj(a, b, c) = ab + ac + bc - 2abc`.
#[inline]
pub fn gate_maj_fp(a: Fp, b: Fp, c: Fp) -> Fp {
    let ab = a * b;
    let apb = a + b;
    ab + c * (apb - (ab + ab))
}

#[inline]
pub fn gate_maj_ext<E: ExtField>(a: E, b: E, c: E) -> E {
    let ab = a * b;
    let apb = a + b;
    ab + c * (apb - (ab + ab))
}

/// Reference to a 64-bit (or 32-bit) SHA word entering a bitwise stream in Sumcheck A.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitWordRef {
    /// Identically zero (unused slot, e.g., `i < 16` for W-schedule).
    Zero,
    /// Compile-time constant 64-bit word (zero-extended for SHA-256).
    Const(u64),
    /// Dynamic 64-bit word stored as 22 consecutive 3-bit limbs at `words512[idx]`.
    Dyn512(u32),
    /// Dynamic 32-bit word stored as 11 consecutive 3-bit limbs at `words256[idx]`.
    Dyn256(u32),
}

/// Reference to a word appearing linearly in a Sumcheck A RHS modular-addition equation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RhsWordOp {
    /// 22 consecutive 3-bit limbs starting at `priv_slot` (`24 + 24 + 16` bits).
    Limbs3_64 { priv_slot: u32, sign: i8 },
    /// 8 arbitrary `priv_slot`s of LE bytes (`24 + 24 + 16` bits).
    Bytes64 { priv_slots: [u32; 8], sign: i8 },
    /// 11 consecutive 3-bit limbs starting at `priv_slot` (`24 + 8` bits).
    Limbs3_32 { priv_slot: u32, sign: i8 },
    /// 4 arbitrary `priv_slot`s of LE bytes (`24 + 8` bits).
    Bytes32 { priv_slots: [u32; 4], sign: i8 },
}

/// One modular-addition RHS equation (`24 + 24 + 16` for SHA-512, `24 + 8` for SHA-256):
/// `sum_bits(gate_op) == sum(sign * word_L) + 2^{b_L} * c_L - c_{L-1} + const_L`
/// Wait: sign convention!
///   `out = sum_inputs + gate_op + const_k (mod 2^W)`
///   `<=> gate_op == out - sum_inputs - const_k + 2^{b_L} * c_L - c_{L-1}`
///   So `const_limbs[L]` stores `-const_k_L (mod KOALA_P)` (or we store `const_add: u64` and subtract!).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RhsAddEq {
    /// Constant subtracted from RHS (i.e. `K[i] + const_inputs` added on the LHS of `out = ...`).
    /// Stored as unsigned limb constants `[k0, k1, k2]` (`k2 = 0` for SHA-256) that are SUBTRACTED from RHS!
    pub const_sub: [u32; 3],
    /// Private-witness word operands (positive for `out`, negative for dynamic addends).
    pub ops: Vec<RhsWordOp>,
    /// Private-witness slots of carries (`[c0, c1, c2]` for SHA-512, `[c0, c1, u32::MAX]` for SHA-256).
    pub carry_priv_slots: [u32; 3],
    /// Whether this equation is active (false for `W_sched` when `i < 16`).
    pub active: bool,
}

/// Complete deterministic specification of ONE Sumcheck A row `r ∈ 0..1,888`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShaBitRow {
    pub is_256: bool,
    /// Word inputs to the 3 gate groups:
    /// - `e, f, g` (for `Σ1(e) + Ch(e,f,g)`)
    /// - `a, b, c` (for `Σ0(a) + Maj(a,b,c)`)
    /// - `w15, w2` (for `σ0(w15) + σ1(w2)`, `BitWordRef::Zero` if `i < 16`)
    pub e: BitWordRef,
    pub f: BitWordRef,
    pub g: BitWordRef,
    pub a: BitWordRef,
    pub b: BitWordRef,
    pub c: BitWordRef,
    pub w15: BitWordRef,
    pub w2: BitWordRef,
    /// Three modular-addition RHS equations bound to this row's bitwise gate outputs:
    /// - `eq_e`: `S1 + Ch == RHS_e`
    /// - `eq_a`: `(S1 + Ch) + (S0 + Maj) == RHS_a`
    /// - `eq_w`: `s0 + s1 == RHS_w` (active iff `i >= 16`)
    pub eq_e: RhsAddEq,
    pub eq_a: RhsAddEq,
    pub eq_w: RhsAddEq,
}

/// Complete, witness-oblivious deterministic schedule for ALL SHA-512 & SHA-256 Bit-GKR constraints!
/// Stored compactly inside `ConstraintSystem` & `VerifierKey` (`vk.bin` `BPQVK003`, ~190 KB).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShaBitGkrSchedule {
    /// Starting `priv_slot` (`var - (1 + num_pub)`) for each dynamic SHA-512 word (`22` consecutive 3-bit limbs).
    pub words512_priv_start: Vec<u32>,
    /// Starting `priv_slot` for each dynamic SHA-256 word (`11` consecutive 3-bit limbs).
    pub words256_priv_start: Vec<u32>,
    /// `priv_slot` of every 3-bit carry (`c ∈ [0..7]`) checked by `Sumcheck B`'s `range8(x) = 0`.
    pub carry_priv_slots: Vec<u32>,
    /// Active Sumcheck A rows (`rows.len() <= BITGKR_BLIND_ROW_START = 2041`).
    pub rows: Vec<ShaBitRow>,
    /// 7 R1CS-verified `Fp` blinding rows at `r = 2041..2048, k = 0`:
    /// Each entry stores `(stream_priv_slots[18], gate_out_priv_slots[3], block_priv_start)` where
    /// all witness vars of that blinding row are allocated contiguously starting at `block_priv_start`
    /// so `refresh_blind_rows_in_z` can re-randomize all 7 rows with fresh OS-CSPRNG per proof!
    pub blind_rows: Vec<([u32; BITGKR_NUM_STREAMS], [u32; 3], u32)>,
}

impl ShaBitGkrSchedule {
    pub fn is_active(&self) -> bool {
        !self.rows.is_empty()
    }

    /// Dynamic Sumcheck A row log-dimension (`11` for single BIP-86, `12..15` for `N=4..64` batches).
    #[inline]
    pub fn log_r(&self) -> usize {
        if self.rows.is_empty() {
            return 0;
        }
        (self.rows.len() + BITGKR_BLIND_ROWS)
            .next_power_of_two()
            .max(16)
            .trailing_zeros() as usize
    }

    #[inline]
    pub fn n_rows(&self) -> usize {
        1usize << self.log_r()
    }

    #[inline]
    pub fn blind_row_start(&self) -> usize {
        self.n_rows() - BITGKR_BLIND_ROWS
    }

    #[inline]
    pub fn off256(&self) -> usize {
        self.words512_priv_start.len() * 22
    }

    #[inline]
    pub fn off_carries(&self) -> usize {
        self.off256() + self.words256_priv_start.len() * 11
    }

    #[inline]
    pub fn num_real_d(&self) -> usize {
        self.off_carries() + self.carry_priv_slots.len()
    }

    /// Dynamic Sumcheck B limb log-dimension (`17` for single BIP-86, `18..21` for `N=4..64` batches).
    #[inline]
    pub fn scb_vars(&self) -> usize {
        if self.rows.is_empty() {
            return 0;
        }
        (self.num_real_d() + BITGKR_D_BLIND_LEN)
            .next_power_of_two()
            .max(256)
            .trailing_zeros() as usize
    }

    #[inline]
    pub fn n_d(&self) -> usize {
        1usize << self.scb_vars()
    }

    #[inline]
    pub fn d_blind_start(&self) -> usize {
        self.n_d() - BITGKR_D_BLIND_LEN
    }

    /// Number of `G`-elements in Sumcheck A's CFS17 mask (`1 + log_r*3 + 6*4`).
    #[inline]
    pub fn sca_mask_ext_len(&self) -> usize {
        1 + self.log_r() * 3 + BITGKR_LOG_K * 4
    }

    /// Number of `G`-elements in Sumcheck B's CFS17 mask (`1 + scb_vars*9`).
    #[inline]
    pub fn scb_mask_ext_len(&self) -> usize {
        1 + self.scb_vars() * 9
    }

    /// Total `G`-elements serialized on the wire for Bit-GKR (`Sumcheck A + Sumcheck B`).
    #[inline]
    pub fn wire_ext_len(&self) -> usize {
        (1 + self.log_r() * 3 + BITGKR_LOG_K * 4 + BITGKR_NUM_STREAMS + 1)
            + (1 + self.scb_vars() * 9 + 2)
    }

    /// Map a real `D` index `d_idx ∈ 0..num_real_d()` to its private witness slot `priv_slot`.
    #[inline]
    pub fn d_idx_to_priv_slot(&self, d_idx: usize) -> u32 {
        let o256 = self.off256();
        if d_idx < o256 {
            let w = d_idx / 22;
            let l = d_idx % 22;
            self.words512_priv_start[w] + (l as u32)
        } else {
            let oc = self.off_carries();
            if d_idx < oc {
                let rel = d_idx - o256;
                let w = rel / 11;
                let l = rel % 11;
                self.words256_priv_start[w] + (l as u32)
            } else {
                self.carry_priv_slots[d_idx - oc]
            }
        }
    }

    /// Build the flat `priv_slot` table of length `num_real_d()` in `O(num_real_d)`.
    pub fn build_real_d_priv_slots(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.num_real_d());
        for &s in &self.words512_priv_start {
            for l in 0..22u32 {
                out.push(s + l);
            }
        }
        for &s in &self.words256_priv_start {
            for l in 0..11u32 {
                out.push(s + l);
            }
        }
        out.extend_from_slice(&self.carry_priv_slots);
        out
    }

    /// Allocate the 7 R1CS-verified `Fp` HVZK blinding rows at `r = 2041..2048, k = 0`!
    /// Uses OS-CSPRNG when `blind_vals = Some(...)` (prover) or deterministic zeros when `None` (dummy verifier VK).
    pub fn allocate_blind_rows(
        &mut self,
        cs: &mut ConstraintSystem,
        blind_streams: Option<&[[Fp; BITGKR_NUM_STREAMS]; BITGKR_BLIND_ROWS]>,
    ) {
        assert!(self.blind_rows.is_empty(), "blind rows already allocated");
        assert!(self.rows.len() + BITGKR_BLIND_ROWS <= (1usize << 20), "too many SHA rows: {}", self.rows.len());
        let base_pub = 1 + cs.num_pub;
        for row_t in 0..BITGKR_BLIND_ROWS {
            let vals = match blind_streams {
                Some(b) => b[row_t],
                None => [Fp::ZERO; BITGKR_NUM_STREAMS],
            };
            let mut u_vars = [0usize; BITGKR_NUM_STREAMS];
            let mut u_priv = [0u32; BITGKR_NUM_STREAMS];
            for s in 0..BITGKR_NUM_STREAMS {
                let v = cs.alloc_witness(vals[s]);
                u_vars[s] = v;
                u_priv[s] = (v - base_pub) as u32;
            }
            // Helper: enforce `XOR3(x, y, z)` in 2 R1CS muls + 2 witness vars!
            let r1cs_xor3 = |cs: &mut ConstraintSystem, x: Var, y: Var, z: Var| -> LinearComb {
                let xv = cs.z[x];
                let yv = cs.z[y];
                let zv = cs.z[z];
                let xy_v = cs.alloc_witness(xv * yv);
                cs.enforce(LinearComb::var(x), LinearComb::var(y), LinearComb::var(xy_v));
                // s2 = x + y - 2*xy
                let mut s2_lc = LinearComb::var(x);
                s2_lc.add_term(y, Fp::ONE);
                s2_lc.add_term(xy_v, -Fp::TWO);
                let s2_val = xv + yv - (xv * yv + xv * yv);
                let s2z_v = cs.alloc_witness(s2_val * zv);
                cs.enforce(s2_lc.clone(), LinearComb::var(z), LinearComb::var(s2z_v));
                let mut out = s2_lc;
                out.add_term(z, Fp::ONE);
                out.add_term(s2z_v, -Fp::TWO);
                out
            };
            // 1. g_t1 = XOR3(u0, u1, u2) + Ch(u3, u4, u5)
            let x_s1 = r1cs_xor3(cs, u_vars[0], u_vars[1], u_vars[2]);
            let mut fmg = LinearComb::var(u_vars[4]);
            fmg.add_term(u_vars[5], -Fp::ONE);
            let e_fmg_val = cs.z[u_vars[3]] * (cs.z[u_vars[4]] - cs.z[u_vars[5]]);
            let e_fmg = cs.alloc_witness(e_fmg_val);
            cs.enforce(LinearComb::var(u_vars[3]), fmg, LinearComb::var(e_fmg));
            let mut g_t1_lc = x_s1;
            g_t1_lc.add_term(u_vars[5], Fp::ONE);
            g_t1_lc.add_term(e_fmg, Fp::ONE);
            let g_t1_v = cs.alloc_witness(g_t1_lc.eval(&cs.z));
            cs.enforce_eq(g_t1_lc, LinearComb::var(g_t1_v));

            // 2. g_a = XOR3(u6, u7, u8) + Maj(u9, u10, u11)
            let x_s0 = r1cs_xor3(cs, u_vars[6], u_vars[7], u_vars[8]);
            let av = cs.z[u_vars[9]];
            let bv = cs.z[u_vars[10]];
            let cv = cs.z[u_vars[11]];
            let ab_v = cs.alloc_witness(av * bv);
            cs.enforce(LinearComb::var(u_vars[9]), LinearComb::var(u_vars[10]), LinearComb::var(ab_v));
            let mut apb_m2ab = LinearComb::var(u_vars[9]);
            apb_m2ab.add_term(u_vars[10], Fp::ONE);
            apb_m2ab.add_term(ab_v, -Fp::TWO);
            let maj_t_val = cv * (av + bv - (av * bv + av * bv));
            let maj_t = cs.alloc_witness(maj_t_val);
            cs.enforce(LinearComb::var(u_vars[11]), apb_m2ab, LinearComb::var(maj_t));
            let mut g_a_lc = x_s0;
            g_a_lc.add_term(ab_v, Fp::ONE);
            g_a_lc.add_term(maj_t, Fp::ONE);
            let g_a_v = cs.alloc_witness(g_a_lc.eval(&cs.z));
            cs.enforce_eq(g_a_lc, LinearComb::var(g_a_v));

            // 3. g_w = XOR3(u12, u13, u14) + XOR3(u15, u16, u17)
            let x_w0 = r1cs_xor3(cs, u_vars[12], u_vars[13], u_vars[14]);
            let x_w1 = r1cs_xor3(cs, u_vars[15], u_vars[16], u_vars[17]);
            let mut g_w_lc = x_w0;
            g_w_lc.add_lc(&x_w1, Fp::ONE);
            let g_w_v = cs.alloc_witness(g_w_lc.eval(&cs.z));
            cs.enforce_eq(g_w_lc, LinearComb::var(g_w_v));

            let block_start = u_priv[0];
            let outs = [
                (g_t1_v - base_pub) as u32,
                (g_a_v - base_pub) as u32,
                (g_w_v - base_pub) as u32,
            ];
            self.blind_rows.push((u_priv, outs, block_start));
        }
    }

    /// Re-randomize all 7 R1CS-verified blinding rows in a prover-local `z_work` witness vector
    /// using fresh OS-CSPRNG entropy so every single proof has independent `Uniform(G)` blinding
    /// across all 18 Sumcheck A bit-streams while preserving 100% R1CS satisfaction!
    pub fn refresh_blind_rows_in_z(&self, z: &mut [Fp], num_pub: usize, rng: &mut crate::rng::ZkRng) {
        let base = 1 + num_pub;
        for &(u_priv, outs, block_start) in &self.blind_rows {
            // Order of allocations inside `allocate_blind_rows`:
            //  0..18: u[0..18]
            //  18, 19: x_s1 (xy, s2z)
            //  20: e_fmg
            //  21: g_t1
            //  22, 23: x_s0 (xy, s2z)
            //  24: ab
            //  25: maj_t
            //  26: g_a
            //  27, 28: x_w0 (xy, s2z)
            //  29, 30: x_w1 (xy, s2z)
            //  31: g_w
            let b = base + (block_start as usize);
            let mut u = [Fp::ZERO; BITGKR_NUM_STREAMS];
            for s in 0..BITGKR_NUM_STREAMS {
                debug_assert_eq!(u_priv[s], block_start + s as u32);
                u[s] = rng.next_fp();
                z[b + s] = u[s];
            }
            let eval_xor3_fill = |z: &mut [Fp], off: usize, x: Fp, y: Fp, w: Fp| -> Fp {
                let xy = x * y;
                let s2 = x + y - (xy + xy);
                let s2w = s2 * w;
                z[off] = xy;
                z[off + 1] = s2w;
                s2 + w - (s2w + s2w)
            };
            let xs1 = eval_xor3_fill(z, b + 18, u[0], u[1], u[2]);
            let efmg = u[3] * (u[4] - u[5]);
            z[b + 20] = efmg;
            let gt1 = xs1 + u[5] + efmg;
            z[b + 21] = gt1;
            debug_assert_eq!(outs[0], block_start + 21);

            let xs0 = eval_xor3_fill(z, b + 22, u[6], u[7], u[8]);
            let ab = u[9] * u[10];
            z[b + 24] = ab;
            let maj_t = u[11] * (u[9] + u[10] - (ab + ab));
            z[b + 25] = maj_t;
            let ga = xs0 + ab + maj_t;
            z[b + 26] = ga;
            debug_assert_eq!(outs[1], block_start + 26);

            let xw0 = eval_xor3_fill(z, b + 27, u[12], u[13], u[14]);
            let xw1 = eval_xor3_fill(z, b + 29, u[15], u[16], u[17]);
            let gw = xw0 + xw1;
            z[b + 31] = gw;
            debug_assert_eq!(outs[2], block_start + 31);
        }
    }

    /// Exact algebraic witness check verifying EVERY 3-bit limb, top-limb bound, carry range,
    /// and modular-addition bitwise equation directly against `cs.z`!
    pub fn check_witness(&self, cs: &ConstraintSystem) -> Result<(), String> {
        let base = 1 + cs.num_pub;
        let priv_z = &cs.z[base..];
        let d_cap = self.d_blind_start();
        if self.num_real_d() > d_cap {
            return Err(format!(
                "sha_bitgkr: num_real_d {} exceeds capacity {}",
                self.num_real_d(),
                d_cap
            ));
        }
        // 1. Check all 3-bit limbs & top-limb bounds
        let mut w512_u64 = Vec::with_capacity(self.words512_priv_start.len());
        for (wi, &s) in self.words512_priv_start.iter().enumerate() {
            let mut val = 0u64;
            for l in 0..22usize {
                let v = priv_z[s as usize + l].0;
                if v >= 8 {
                    return Err(format!("sha_bitgkr: w512[{}] limb {} = {} >= 8", wi, l, v));
                }
                if l == 21 && v >= 2 {
                    return Err(format!("sha_bitgkr: w512[{}] top limb = {} >= 2", wi, v));
                }
                val |= (v as u64) << (3 * l);
            }
            w512_u64.push(val);
        }
        let mut w256_u32 = Vec::with_capacity(self.words256_priv_start.len());
        for (wi, &s) in self.words256_priv_start.iter().enumerate() {
            let mut val = 0u32;
            for l in 0..11usize {
                let v = priv_z[s as usize + l].0;
                if v >= 8 {
                    return Err(format!("sha_bitgkr: w256[{}] limb {} = {} >= 8", wi, l, v));
                }
                if l == 10 && v >= 4 {
                    return Err(format!("sha_bitgkr: w256[{}] top limb = {} >= 4", wi, v));
                }
                val |= v << (3 * l);
            }
            w256_u32.push(val);
        }
        for (ci, &s) in self.carry_priv_slots.iter().enumerate() {
            if priv_z[s as usize].0 >= 8 {
                return Err(format!("sha_bitgkr: carry[{}] = {} >= 8", ci, priv_z[s as usize].0));
            }
        }

        let eval_wref = |wr: BitWordRef| -> u64 {
            match wr {
                BitWordRef::Zero => 0,
                BitWordRef::Const(v) => v,
                BitWordRef::Dyn512(idx) => w512_u64[idx as usize],
                BitWordRef::Dyn256(idx) => w256_u32[idx as usize] as u64,
            }
        };

        let eval_rhs = |eq: &RhsAddEq, is_256: bool| -> [Fp; 3] {
            let mut out = [Fp::ZERO; 3];
            let n_l = if is_256 { 2 } else { 3 };
            for l in 0..n_l {
                out[l] -= Fp::new(eq.const_sub[l]);
            }
            for op in &eq.ops {
                match *op {
                    RhsWordOp::Limbs3_64 { priv_slot, sign } => {
                        let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                        let s = priv_slot as usize;
                        let mut acc0 = Fp::ZERO;
                        let mut acc1 = Fp::ZERO;
                        for j in 0..8 {
                            let p8 = Fp::new(1u32 << (3 * j));
                            acc0 += priv_z[s + j] * p8;
                            acc1 += priv_z[s + 8 + j] * p8;
                        }
                        let mut acc2 = Fp::ZERO;
                        for j in 0..5 {
                            acc2 += priv_z[s + 16 + j] * Fp::new(1u32 << (3 * j));
                        }
                        acc2 += priv_z[s + 21] * Fp::new(1u32 << 15);
                        out[0] += sgn * acc0;
                        out[1] += sgn * acc1;
                        out[2] += sgn * acc2;
                    }
                    RhsWordOp::Bytes64 { priv_slots, sign } => {
                        let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                        let acc0 = priv_z[priv_slots[0] as usize]
                            + priv_z[priv_slots[1] as usize] * Fp::new(256)
                            + priv_z[priv_slots[2] as usize] * Fp::new(65536);
                        let acc1 = priv_z[priv_slots[3] as usize]
                            + priv_z[priv_slots[4] as usize] * Fp::new(256)
                            + priv_z[priv_slots[5] as usize] * Fp::new(65536);
                        let acc2 = priv_z[priv_slots[6] as usize]
                            + priv_z[priv_slots[7] as usize] * Fp::new(256);
                        out[0] += sgn * acc0;
                        out[1] += sgn * acc1;
                        out[2] += sgn * acc2;
                    }
                    RhsWordOp::Limbs3_32 { priv_slot, sign } => {
                        let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                        let s = priv_slot as usize;
                        let mut acc0 = Fp::ZERO;
                        for j in 0..8 {
                            acc0 += priv_z[s + j] * Fp::new(1u32 << (3 * j));
                        }
                        let acc1 = priv_z[s + 8]
                            + priv_z[s + 9] * Fp::new(8)
                            + priv_z[s + 10] * Fp::new(64);
                        out[0] += sgn * acc0;
                        out[1] += sgn * acc1;
                    }
                    RhsWordOp::Bytes32 { priv_slots, sign } => {
                        let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                        let acc0 = priv_z[priv_slots[0] as usize]
                            + priv_z[priv_slots[1] as usize] * Fp::new(256)
                            + priv_z[priv_slots[2] as usize] * Fp::new(65536);
                        let acc1 = priv_z[priv_slots[3] as usize];
                        out[0] += sgn * acc0;
                        out[1] += sgn * acc1;
                    }
                }
            }
            let shifts: [u32; 3] = if is_256 { [1 << 24, 1 << 8, 0] } else { [1 << 24, 1 << 24, 1 << 16] };
            for l in 0..n_l {
                let c_cur = priv_z[eq.carry_priv_slots[l] as usize];
                out[l] += c_cur * Fp::new(shifts[l]);
                if l > 0 {
                    let c_prev = priv_z[eq.carry_priv_slots[l - 1] as usize];
                    out[l] -= c_prev;
                }
            }
            out
        };

        let limbs_of_sum = |v1: u64, v2: u64, is_256: bool| -> [Fp; 3] {
            if is_256 {
                let a = v1 as u32;
                let b = v2 as u32;
                let l0 = ((a & 0xFFFFFF) as u64) + ((b & 0xFFFFFF) as u64);
                let l1 = ((a >> 24) as u64) + ((b >> 24) as u64);
                [Fp::new(l0 as u32), Fp::new(l1 as u32), Fp::ZERO]
            } else {
                let l0 = (v1 & 0xFFFFFF) + (v2 & 0xFFFFFF);
                let l1 = ((v1 >> 24) & 0xFFFFFF) + ((v2 >> 24) & 0xFFFFFF);
                let l2 = (v1 >> 48) + (v2 >> 48);
                [Fp::new(l0 as u32), Fp::new(l1 as u32), Fp::new(l2 as u32)]
            }
        };

        for (r, row) in self.rows.iter().enumerate() {
            let ev = eval_wref(row.e);
            let fv = eval_wref(row.f);
            let gv = eval_wref(row.g);
            let av = eval_wref(row.a);
            let bv = eval_wref(row.b);
            let cv = eval_wref(row.c);
            let w15v = eval_wref(row.w15);
            let w2v = eval_wref(row.w2);
            let (s1, ch, s0, maj, ws0, ws1) = if row.is_256 {
                let (e, f, g, a, b, c, w15, w2) = (
                    ev as u32, fv as u32, gv as u32, av as u32, bv as u32, cv as u32, w15v as u32, w2v as u32,
                );
                (
                    (e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25)) as u64,
                    ((e & f) ^ ((!e) & g)) as u64,
                    (a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)) as u64,
                    ((a & b) ^ (a & c) ^ (b & c)) as u64,
                    (w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3)) as u64,
                    (w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10)) as u64,
                )
            } else {
                (
                    ev.rotate_right(14) ^ ev.rotate_right(18) ^ ev.rotate_right(41),
                    (ev & fv) ^ ((!ev) & gv),
                    av.rotate_right(28) ^ av.rotate_right(34) ^ av.rotate_right(39),
                    (av & bv) ^ (av & cv) ^ (bv & cv),
                    w15v.rotate_right(1) ^ w15v.rotate_right(8) ^ (w15v >> 7),
                    w2v.rotate_right(19) ^ w2v.rotate_right(61) ^ (w2v >> 6),
                )
            };
            let lhs_e = limbs_of_sum(s1, ch, row.is_256);
            let rhs_e = eval_rhs(&row.eq_e, row.is_256);
            if lhs_e != rhs_e {
                return Err(format!("sha_bitgkr row {} eq_e mismatch: {:?} != {:?}", r, lhs_e, rhs_e));
            }
            let lhs_a_part = limbs_of_sum(s0, maj, row.is_256);
            let lhs_a = [lhs_e[0] + lhs_a_part[0], lhs_e[1] + lhs_a_part[1], lhs_e[2] + lhs_a_part[2]];
            let rhs_a = eval_rhs(&row.eq_a, row.is_256);
            if lhs_a != rhs_a {
                return Err(format!("sha_bitgkr row {} eq_a mismatch: {:?} != {:?}", r, lhs_a, rhs_a));
            }
            if row.eq_w.active {
                let lhs_w = limbs_of_sum(ws0, ws1, row.is_256);
                let rhs_w = eval_rhs(&row.eq_w, row.is_256);
                if lhs_w != rhs_w {
                    return Err(format!("sha_bitgkr row {} eq_w mismatch: {:?} != {:?}", r, lhs_w, rhs_w));
                }
            }
        }
        Ok(())
    }
}

// ============================================================================
// SHA-512 & SHA-256 3-Bit Bit-GKR Gadgets
// ============================================================================

pub const SHA512_IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

pub const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Register ONLY the 256-row `T_hmac_xor` table (`[b, b ^ 0x36, b ^ 0x5c]`).
/// ZERO `T_xor8` (`65,536` rows!), ZERO `T_and8` (`6,561` rows!), ZERO `T_maj4`, ZERO `T_sha512_*`, ZERO `T_u3`!
pub fn register_hmac_xor_table(cs: &mut ConstraintSystem) -> u32 {
    let rows: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| vec![Fp::new(b), Fp::new(b ^ 0x36), Fp::new(b ^ 0x5c)])
        .collect();
    let id = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id, "T_hmac_xor", rows));
    id
}

#[derive(Clone, Copy)]
enum ByteInput {
    Const(u8),
    Dyn(Var),
}

#[derive(Clone, Copy)]
enum Word64Rep {
    Const(u64),
    Limbs3 { word_id: u32, start_var: Var, val: u64 },
    Bytes { vars: [Var; 8], val: u64 },
}

impl Word64Rep {
    fn val(self) -> u64 {
        match self {
            Word64Rep::Const(v) => v,
            Word64Rep::Limbs3 { val, .. } | Word64Rep::Bytes { val, .. } => val,
        }
    }
    fn bit_ref(self) -> BitWordRef {
        match self {
            Word64Rep::Const(v) => BitWordRef::Const(v),
            Word64Rep::Limbs3 { word_id, .. } => BitWordRef::Dyn512(word_id),
            Word64Rep::Bytes { .. } => unreachable!("Bytes word cannot enter bitwise op!"),
        }
    }
    fn to_rhs_op(self, base_pub: usize, sign: i8) -> Option<RhsWordOp> {
        match self {
            Word64Rep::Const(_) => None,
            Word64Rep::Limbs3 { start_var, .. } => Some(RhsWordOp::Limbs3_64 {
                priv_slot: (start_var - base_pub) as u32,
                sign,
            }),
            Word64Rep::Bytes { vars, .. } => Some(RhsWordOp::Bytes64 {
                priv_slots: std::array::from_fn(|i| (vars[i] - base_pub) as u32),
                sign,
            }),
        }
    }
    fn limb_lcs(self) -> [LinearComb; 3] {
        match self {
            Word64Rep::Const(v) => [
                LinearComb::constant(Fp::new((v & 0xFFFFFF) as u32)),
                LinearComb::constant(Fp::new(((v >> 24) & 0xFFFFFF) as u32)),
                LinearComb::constant(Fp::new((v >> 48) as u32)),
            ],
            Word64Rep::Limbs3 { start_var, .. } => {
                let mut l0 = LinearComb::zero();
                let mut l1 = LinearComb::zero();
                for j in 0..8 {
                    let s = Fp::new(1u32 << (3 * j));
                    l0.add_term(start_var + j, s);
                    l1.add_term(start_var + 8 + j, s);
                }
                let mut l2 = LinearComb::zero();
                for j in 0..5 {
                    l2.add_term(start_var + 16 + j, Fp::new(1u32 << (3 * j)));
                }
                l2.add_term(start_var + 21, Fp::new(1u32 << 15));
                [l0, l1, l2]
            }
            Word64Rep::Bytes { vars, .. } => {
                let mut l0 = LinearComb::var(vars[0]);
                l0.add_term(vars[1], Fp::new(256));
                l0.add_term(vars[2], Fp::new(65536));
                let mut l1 = LinearComb::var(vars[3]);
                l1.add_term(vars[4], Fp::new(256));
                l1.add_term(vars[5], Fp::new(65536));
                let mut l2 = LinearComb::var(vars[6]);
                l2.add_term(vars[7], Fp::new(256));
                [l0, l1, l2]
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Word32Rep {
    Const(u32),
    Limbs3 { word_id: u32, start_var: Var, val: u32 },
    Bytes { vars: [Var; 4], val: u32 },
}

impl Word32Rep {
    fn val(self) -> u32 {
        match self {
            Word32Rep::Const(v) => v,
            Word32Rep::Limbs3 { val, .. } | Word32Rep::Bytes { val, .. } => val,
        }
    }
    fn bit_ref(self) -> BitWordRef {
        match self {
            Word32Rep::Const(v) => BitWordRef::Const(v as u64),
            Word32Rep::Limbs3 { word_id, .. } => BitWordRef::Dyn256(word_id),
            Word32Rep::Bytes { .. } => unreachable!("Bytes32 word cannot enter bitwise op!"),
        }
    }
    fn to_rhs_op(self, base_pub: usize, sign: i8) -> Option<RhsWordOp> {
        match self {
            Word32Rep::Const(_) => None,
            Word32Rep::Limbs3 { start_var, .. } => Some(RhsWordOp::Limbs3_32 {
                priv_slot: (start_var - base_pub) as u32,
                sign,
            }),
            Word32Rep::Bytes { vars, .. } => Some(RhsWordOp::Bytes32 {
                priv_slots: std::array::from_fn(|i| (vars[i] - base_pub) as u32),
                sign,
            }),
        }
    }
    fn limb_lcs(self) -> [LinearComb; 2] {
        match self {
            Word32Rep::Const(v) => [
                LinearComb::constant(Fp::new(v & 0xFFFFFF)),
                LinearComb::constant(Fp::new(v >> 24)),
            ],
            Word32Rep::Limbs3 { start_var, .. } => {
                let mut l0 = LinearComb::zero();
                for j in 0..8 {
                    l0.add_term(start_var + j, Fp::new(1u32 << (3 * j)));
                }
                let mut l1 = LinearComb::var(start_var + 8);
                l1.add_term(start_var + 9, Fp::new(8));
                l1.add_term(start_var + 10, Fp::new(64));
                [l0, l1]
            }
            Word32Rep::Bytes { vars, .. } => {
                let mut l0 = LinearComb::var(vars[0]);
                l0.add_term(vars[1], Fp::new(256));
                l0.add_term(vars[2], Fp::new(65536));
                [l0, LinearComb::var(vars[3])]
            }
        }
    }
}

fn alloc_word64_limbs3(cs: &mut ConstraintSystem, sched: &mut ShaBitGkrSchedule, val: u64) -> Word64Rep {
    let base_pub = 1 + cs.num_pub;
    let word_id = sched.words512_priv_start.len() as u32;
    let start_var = cs.alloc_witness(Fp::new((val & 7) as u32));
    for l in 1..22usize {
        let mask = if l < 21 { 7u64 } else { 1u64 };
        let v = cs.alloc_witness(Fp::new(((val >> (3 * l)) & mask) as u32));
        debug_assert_eq!(v, start_var + l);
    }
    sched.words512_priv_start.push((start_var - base_pub) as u32);
    Word64Rep::Limbs3 { word_id, start_var, val }
}

fn alloc_word32_limbs3(cs: &mut ConstraintSystem, sched: &mut ShaBitGkrSchedule, val: u32) -> Word32Rep {
    let base_pub = 1 + cs.num_pub;
    let word_id = sched.words256_priv_start.len() as u32;
    let start_var = cs.alloc_witness(Fp::new(val & 7));
    for l in 1..11usize {
        let mask = if l < 10 { 7u32 } else { 3u32 };
        let v = cs.alloc_witness(Fp::new((val >> (3 * l)) & mask));
        debug_assert_eq!(v, start_var + l);
    }
    sched.words256_priv_start.push((start_var - base_pub) as u32);
    Word32Rep::Limbs3 { word_id, start_var, val }
}

fn alloc_word64_bytes(cs: &mut ConstraintSystem, id_byte: u32, val: u64) -> Word64Rep {
    let vars: [Var; 8] = std::array::from_fn(|k| {
        let v = cs.alloc_witness(Fp::new(((val >> (8 * k)) & 0xFF) as u32));
        enforce_byte(cs, id_byte, v);
        v
    });
    Word64Rep::Bytes { vars, val }
}

fn alloc_word32_bytes(cs: &mut ConstraintSystem, id_byte: u32, val: u32) -> Word32Rep {
    let vars: [Var; 4] = std::array::from_fn(|k| {
        let v = cs.alloc_witness(Fp::new((val >> (8 * k)) & 0xFF));
        enforce_byte(cs, id_byte, v);
        v
    });
    Word32Rep::Bytes { vars, val }
}

/// Bridge 8 already-byte-checked LE `Var`s into a `Word64Rep::Limbs3` in 3 carry-free R1CS constraints!
fn bridge_bytes64_to_limbs3(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    bytes: [Var; 8],
) -> Word64Rep {
    let mut val = 0u64;
    for k in 0..8 {
        val |= (cs.z[bytes[k]].0 as u64) << (8 * k);
    }
    let w_rep = alloc_word64_limbs3(cs, sched, val);
    let b_lcs = Word64Rep::Bytes { vars: bytes, val }.limb_lcs();
    let l_lcs = w_rep.limb_lcs();
    for i in 0..3 {
        cs.enforce_eq(b_lcs[i].clone(), l_lcs[i].clone());
    }
    w_rep
}

/// Bridge 4 already-byte-checked LE `Var`s into a `Word32Rep::Limbs3` in 2 carry-free R1CS constraints!
fn bridge_bytes32_to_limbs3(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    bytes: [Var; 4],
) -> Word32Rep {
    let mut val = 0u32;
    for k in 0..4 {
        val |= cs.z[bytes[k]].0 << (8 * k);
    }
    let w_rep = alloc_word32_limbs3(cs, sched, val);
    let b_lcs = Word32Rep::Bytes { vars: bytes, val }.limb_lcs();
    let l_lcs = w_rep.limb_lcs();
    for i in 0..2 {
        cs.enforce_eq(b_lcs[i].clone(), l_lcs[i].clone());
    }
    w_rep
}

/// Build an `RhsAddEq` for 64-bit `out = sum(addends) + gate_a + gate_b + const_k (mod 2^64)`
/// using `24 + 24 + 16` bits and allocating 3 carries in `sched.carry_priv_slots`!
fn build_rhs_eq64(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    out: Word64Rep,
    addends: &[Word64Rep],
    gate_vals: &[u64],
    const_k: u64,
) -> RhsAddEq {
    let base_pub = 1 + cs.num_pub;
    let mut ops = Vec::with_capacity(1 + addends.len());
    if let Some(op) = out.to_rhs_op(base_pub, 1) {
        ops.push(op);
    }
    let mut const_sub = [
        const_k & 0xFFFFFF,
        (const_k >> 24) & 0xFFFFFF,
        const_k >> 48,
    ];
    let mut lhs_l = const_sub;
    for &g in gate_vals {
        lhs_l[0] += g & 0xFFFFFF;
        lhs_l[1] += (g >> 24) & 0xFFFFFF;
        lhs_l[2] += g >> 48;
    }
    for &w in addends {
        let v = w.val();
        lhs_l[0] += v & 0xFFFFFF;
        lhs_l[1] += (v >> 24) & 0xFFFFFF;
        lhs_l[2] += v >> 48;
        if let Some(op) = w.to_rhs_op(base_pub, -1) {
            ops.push(op);
        } else {
            const_sub[0] += v & 0xFFFFFF;
            const_sub[1] += (v >> 24) & 0xFFFFFF;
            const_sub[2] += v >> 48;
        }
    }
    let out_v = out.val();
    let out_l = [out_v & 0xFFFFFF, (out_v >> 24) & 0xFFFFFF, out_v >> 48];
    let shifts = [24u32, 24u32, 16u32];
    let masks = [0xFFFFFFu64, 0xFFFFFFu64, 0xFFFFu64];
    let mut carry_priv_slots = [0u32; 3];
    let mut c_prev = 0u64;
    for l in 0..3 {
        let tot = lhs_l[l] + c_prev;
        debug_assert_eq!(tot & masks[l], out_l[l], "sha512 bitgkr limb {} mismatch!", l);
        let c_next = tot >> shifts[l];
        debug_assert!(c_next < 8, "sha512 bitgkr carry {} >= 8!", c_next);
        let cv = cs.alloc_witness(Fp::new(c_next as u32));
        let pslot = (cv - base_pub) as u32;
        sched.carry_priv_slots.push(pslot);
        carry_priv_slots[l] = pslot;
        c_prev = c_next;
    }
    RhsAddEq {
        const_sub: [const_sub[0] as u32, const_sub[1] as u32, const_sub[2] as u32],
        ops,
        carry_priv_slots,
        active: true,
    }
}

/// Build an `RhsAddEq` for 32-bit `out = sum(addends) + gate_a + gate_b + const_k (mod 2^32)`
/// using `24 + 8` bits and allocating 2 carries in `sched.carry_priv_slots`!
fn build_rhs_eq32(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    out: Word32Rep,
    addends: &[Word32Rep],
    gate_vals: &[u32],
    const_k: u32,
) -> RhsAddEq {
    let base_pub = 1 + cs.num_pub;
    let mut ops = Vec::with_capacity(1 + addends.len());
    if let Some(op) = out.to_rhs_op(base_pub, 1) {
        ops.push(op);
    }
    let mut const_sub = [(const_k & 0xFFFFFF) as u64, (const_k >> 24) as u64, 0u64];
    let mut lhs_l = const_sub;
    for &g in gate_vals {
        lhs_l[0] += (g & 0xFFFFFF) as u64;
        lhs_l[1] += (g >> 24) as u64;
    }
    for &w in addends {
        let v = w.val();
        lhs_l[0] += (v & 0xFFFFFF) as u64;
        lhs_l[1] += (v >> 24) as u64;
        if let Some(op) = w.to_rhs_op(base_pub, -1) {
            ops.push(op);
        } else {
            const_sub[0] += (v & 0xFFFFFF) as u64;
            const_sub[1] += (v >> 24) as u64;
        }
    }
    let out_v = out.val();
    let out_l = [(out_v & 0xFFFFFF) as u64, (out_v >> 24) as u64];
    let shifts = [24u32, 8u32];
    let masks = [0xFFFFFFu64, 0xFFu64];
    let mut carry_priv_slots = [u32::MAX; 3];
    let mut c_prev = 0u64;
    for l in 0..2 {
        let tot = lhs_l[l] + c_prev;
        debug_assert_eq!(tot & masks[l], out_l[l], "sha256 bitgkr limb {} mismatch!", l);
        let c_next = tot >> shifts[l];
        debug_assert!(c_next < 8, "sha256 bitgkr carry {} >= 8!", c_next);
        let cv = cs.alloc_witness(Fp::new(c_next as u32));
        let pslot = (cv - base_pub) as u32;
        sched.carry_priv_slots.push(pslot);
        carry_priv_slots[l] = pslot;
        c_prev = c_next;
    }
    RhsAddEq {
        const_sub: [const_sub[0] as u32, const_sub[1] as u32, 0],
        ops,
        carry_priv_slots,
        active: true,
    }
}

/// Enforce 2-operand feed-forward `out = (x + y) mod 2^64` in R1CS with 3 boolean carries (`c ∈ {0, 1}`).
/// Uses ZERO `D` slots and ZERO lookups!
fn enforce_ff_add64(cs: &mut ConstraintSystem, x: Word64Rep, y: Word64Rep, out: Word64Rep) {
    let xl = x.limb_lcs();
    let yl = y.limb_lcs();
    let ol = out.limb_lcs();
    let xv = x.val();
    let yv = y.val();
    let ov = out.val();
    debug_assert_eq!(xv.wrapping_add(yv), ov);
    let x_parts = [xv & 0xFFFFFF, (xv >> 24) & 0xFFFFFF, xv >> 48];
    let y_parts = [yv & 0xFFFFFF, (yv >> 24) & 0xFFFFFF, yv >> 48];
    let shifts = [24u32, 24u32, 16u32];
    let mut prev_c: Option<Var> = None;
    let mut c_val = 0u64;
    for l in 0..3 {
        let tot = x_parts[l] + y_parts[l] + c_val;
        let next_c = tot >> shifts[l];
        debug_assert!(next_c <= 1);
        let cv = cs.alloc_witness(Fp::new(next_c as u32));
        cs.enforce_bool(cv);
        let mut lhs = xl[l].clone();
        lhs.add_lc(&yl[l], Fp::ONE);
        if let Some(pc) = prev_c {
            lhs.add_term(pc, Fp::ONE);
        }
        let mut rhs = ol[l].clone();
        rhs.add_term(cv, Fp::new(1u32 << shifts[l]));
        cs.enforce_eq(lhs, rhs);
        prev_c = Some(cv);
        c_val = next_c;
    }
}

/// Enforce 2-operand feed-forward `out = (x + y) mod 2^32` in R1CS (`24 + 8` bits, 2 boolean carries!).
fn enforce_ff_add32(cs: &mut ConstraintSystem, x: Word32Rep, y: Word32Rep, out: Word32Rep) {
    let xl = x.limb_lcs();
    let yl = y.limb_lcs();
    let ol = out.limb_lcs();
    let xv = x.val();
    let yv = y.val();
    let ov = out.val();
    debug_assert_eq!(xv.wrapping_add(yv), ov);
    let x_parts = [(xv & 0xFFFFFF) as u64, (xv >> 24) as u64];
    let y_parts = [(yv & 0xFFFFFF) as u64, (yv >> 24) as u64];
    let shifts = [24u32, 8u32];
    let mut prev_c: Option<Var> = None;
    let mut c_val = 0u64;
    for l in 0..2 {
        let tot = x_parts[l] + y_parts[l] + c_val;
        let next_c = tot >> shifts[l];
        debug_assert!(next_c <= 1);
        let cv = cs.alloc_witness(Fp::new(next_c as u32));
        cs.enforce_bool(cv);
        let mut lhs = xl[l].clone();
        lhs.add_lc(&yl[l], Fp::ONE);
        if let Some(pc) = prev_c {
            lhs.add_term(pc, Fp::ONE);
        }
        let mut rhs = ol[l].clone();
        rhs.add_term(cv, Fp::new(1u32 << shifts[l]));
        cs.enforce_eq(lhs, rhs);
        prev_c = Some(cv);
        c_val = next_c;
    }
}

/// Output format for SHA-512 compression:
/// - `Midstate`: outputs `[Word64Rep; 8]` with `0,1,2,4,5,6` as `Limbs3` and `3,7` as `Bytes` (zero bridge overhead into next block!)
/// - `DigestBytes`: outputs `[Word64Rep::Bytes; 8]` (all 64 bytes ready for HMAC outer block or BIP-32!)
#[derive(Clone, Copy)]
enum Sha512OutKind {
    Midstate,
    InnerDigestForOuter, // W[0] as Bytes, W[1..8] directly as Limbs3 (zero bridge overhead!)
    FinalBytes,          // All 8 words as Bytes (for HMAC output -> BIP-32 scalars/chaincode!)
    FinalLeft32Bytes,    // ONLY words 0..4 (I_L) as Bytes; skips unused I_R feed-forward (44 priv vars, 32 lookups, 24 R1CS saved/leaf!)
}

/// Complete FIPS 180-4 SHA-512 compression using 3-bit Bit-GKR!
fn gadget_sha512_compress_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    state_in: &[Word64Rep; 8],
    init_w: &[Word64Rep; 16],
    out_kind: Sha512OutKind,
) -> [Word64Rep; 8] {
    // 1. Message schedule W[0..80]
    let mut w_words: Vec<Word64Rep> = Vec::with_capacity(80);
    w_words.extend_from_slice(init_w);
    let mut w_eqs: Vec<Option<(BitWordRef, BitWordRef, RhsAddEq)>> = vec![None; 80];

    for i in 16..80usize {
        let w16 = w_words[i - 16];
        let w15 = w_words[i - 15];
        let w7 = w_words[i - 7];
        let w2 = w_words[i - 2];

        let v15 = w15.val();
        let v2 = w2.val();
        let s0 = v15.rotate_right(1) ^ v15.rotate_right(8) ^ (v15 >> 7);
        let s1 = v2.rotate_right(19) ^ v2.rotate_right(61) ^ (v2 >> 6);
        let wi_val = w16.val().wrapping_add(s0).wrapping_add(w7.val()).wrapping_add(s1);

        if matches!(
            (w16, w15, w7, w2),
            (Word64Rep::Const(_), Word64Rep::Const(_), Word64Rep::Const(_), Word64Rep::Const(_))
        ) {
            w_words.push(Word64Rep::Const(wi_val));
            continue;
        }

        // W[78], W[79] never enter s0 or s1 -> allocate ONLY 8 bytes (saves 44 limbs/compress = 968 limbs)!
        let out_w = if i < 78 {
            alloc_word64_limbs3(cs, sched, wi_val)
        } else {
            alloc_word64_bytes(cs, id_byte, wi_val)
        };
        let eq_w = build_rhs_eq64(cs, sched, out_w, &[w16, w7], &[s0, s1], 0);
        w_eqs[i] = Some((w15.bit_ref(), w2.bit_ref(), eq_w));
        w_words.push(out_w);
    }

    // 2. 80 Compression rounds
    let mut a = state_in[0];
    let mut b = state_in[1];
    let mut c = state_in[2];
    let mut d = state_in[3];
    let mut e = state_in[4];
    let mut f = state_in[5];
    let mut g = state_in[6];
    let mut h = state_in[7];

    for i in 0..80usize {
        let ev = e.val(); let fv = f.val(); let gv = g.val();
        let av = a.val(); let bv = b.val(); let cv = c.val();
        let s1 = ev.rotate_right(14) ^ ev.rotate_right(18) ^ ev.rotate_right(41);
        let ch = (ev & fv) ^ ((!ev) & gv);
        let s0 = av.rotate_right(28) ^ av.rotate_right(34) ^ av.rotate_right(39);
        let maj = (av & bv) ^ (av & cv) ^ (bv & cv);
        let t1 = h.val().wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA512_K[i]).wrapping_add(w_words[i].val());
        let e_new_val = d.val().wrapping_add(t1);
        let a_new_val = t1.wrapping_add(s0).wrapping_add(maj);

        // Round 79 outputs never enter bitwise ops -> allocate ONLY 8 bytes (saves 28 limbs/compress)!
        let e_new = if i < 79 {
            alloc_word64_limbs3(cs, sched, e_new_val)
        } else {
            alloc_word64_bytes(cs, id_byte, e_new_val)
        };
        let a_new = if i < 79 {
            alloc_word64_limbs3(cs, sched, a_new_val)
        } else {
            alloc_word64_bytes(cs, id_byte, a_new_val)
        };

        let eq_e = build_rhs_eq64(cs, sched, e_new, &[d, h, w_words[i]], &[s1, ch], SHA512_K[i]);
        let eq_a = build_rhs_eq64(cs, sched, a_new, &[h, w_words[i]], &[s1, ch, s0, maj], SHA512_K[i]);
        let (w15_ref, w2_ref, eq_w) = match w_eqs[i].take() {
            Some(x) => x,
            None => (BitWordRef::Zero, BitWordRef::Zero, RhsAddEq::default()),
        };

        sched.rows.push(ShaBitRow {
            is_256: false,
            e: e.bit_ref(),
            f: f.bit_ref(),
            g: g.bit_ref(),
            a: a.bit_ref(),
            b: b.bit_ref(),
            c: c.bit_ref(),
            w15: w15_ref,
            w2: w2_ref,
            eq_e,
            eq_a,
            eq_w,
        });

        h = g; g = f; f = e; e = e_new;
        d = c; c = b; b = a; a = a_new;
    }

    // 3. Final feed-forward `state_out[k] = (state_in[k] + final_work[k]) mod 2^64` (R1CS boolean carries!)
    let final_work = [a, b, c, d, e, f, g, h];
    std::array::from_fn(|idx| {
        if matches!(out_kind, Sha512OutKind::FinalLeft32Bytes) && idx >= 4 {
            return Word64Rep::Const(0);
        }
        let sum_val = state_in[idx].val().wrapping_add(final_work[idx].val());
        let want_limbs3 = match out_kind {
            Sha512OutKind::Midstate => idx != 3 && idx != 7,
            Sha512OutKind::InnerDigestForOuter => idx >= 1, // W[0] doesn't need Limbs3, W[1..8] do!
            Sha512OutKind::FinalBytes | Sha512OutKind::FinalLeft32Bytes => false,
        };
        let out_w = if want_limbs3 {
            alloc_word64_limbs3(cs, sched, sum_val)
        } else {
            alloc_word64_bytes(cs, id_byte, sum_val)
        };
        enforce_ff_add64(cs, state_in[idx], final_work[idx], out_w);
        out_w
    })
}

fn parse_block128_to_words64(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    block_be: &[ByteInput; 128],
) -> [Word64Rep; 16] {
    std::array::from_fn(|i| {
        let mut all_const = true;
        let mut val = 0u64;
        for j in 0..8 {
            match block_be[8 * i + (7 - j)] {
                ByteInput::Const(b) => val |= (b as u64) << (8 * j),
                ByteInput::Dyn(_) => { all_const = false; break; }
            }
        }
        if all_const {
            Word64Rep::Const(val)
        } else {
            let le_bytes: [Var; 8] = std::array::from_fn(|j| match block_be[8 * i + (7 - j)] {
                ByteInput::Dyn(v) => v,
                ByteInput::Const(b) => {
                    let v = cs.alloc_witness(Fp::new(b as u32));
                    cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(b as u32)));
                    v
                }
            });
            // W[0] NEVER enters s0 or s1 -> keep as Bytes (zero 3-bit limbs!)
            if i == 0 {
                let mut v = 0u64;
                for k in 0..8 { v |= (cs.z[le_bytes[k]].0 as u64) << (8 * k); }
                Word64Rep::Bytes { vars: le_bytes, val: v }
            } else {
                bridge_bytes64_to_limbs3(cs, sched, le_bytes)
            }
        }
    })
}

fn outer_words_from_inner_digest(inner_st: &[Word64Rep; 8]) -> [Word64Rep; 16] {
    // Inner digest is 64 bytes (= inner_st[0..8]), followed by 0x80 || 0..0 || bitlen(192*8 = 1536)
    std::array::from_fn(|i| {
        if i < 8 {
            inner_st[i]
        } else if i == 8 {
            Word64Rep::Const(0x8000_0000_0000_0000)
        } else if i < 15 {
            Word64Rep::Const(0)
        } else {
            Word64Rep::Const((128 + 64) * 8)
        }
    })
}

fn words64_bytes_to_be64(st: &[Word64Rep; 8]) -> [Var; 64] {
    std::array::from_fn(|i| match st[i / 8] {
        Word64Rep::Bytes { vars, .. } => vars[7 - (i % 8)],
        _ => unreachable!("FinalBytes must produce Word64Rep::Bytes"),
    })
}

/// 3-Bit Bit-GKR `HMAC-SHA512` with precomputed constant midstates (for `"Bitcoin seed"`, 2 compressions!).
pub fn gadget_hmac_sha512_const_key_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    inner_mid: [u64; 8],
    outer_mid: [u64; 8],
    msg_bytes: &[Var],
) -> [Var; 64] {
    assert!(msg_bytes.len() <= 111);
    let inner_bits: u128 = (128 + msg_bytes.len() as u128) * 8;
    let inner_len_be = inner_bits.to_be_bytes();
    let mut inner_blk = [ByteInput::Const(0); 128];
    for (i, &mv) in msg_bytes.iter().enumerate() {
        inner_blk[i] = ByteInput::Dyn(mv);
    }
    inner_blk[msg_bytes.len()] = ByteInput::Const(0x80);
    for i in 0..16 {
        inner_blk[112 + i] = ByteInput::Const(inner_len_be[i]);
    }
    let in_st: [Word64Rep; 8] = std::array::from_fn(|i| Word64Rep::Const(inner_mid[i]));
    let in_w = parse_block128_to_words64(cs, sched, &inner_blk);
    let inner_out = gadget_sha512_compress_bitgkr(
        cs, sched, id_byte, &in_st, &in_w, Sha512OutKind::InnerDigestForOuter,
    );

    let out_st: [Word64Rep; 8] = std::array::from_fn(|i| Word64Rep::Const(outer_mid[i]));
    let out_w = outer_words_from_inner_digest(&inner_out);
    let final_st = gadget_sha512_compress_bitgkr(
        cs, sched, id_byte, &out_st, &out_w, Sha512OutKind::FinalBytes,
    );
    words64_bytes_to_be64(&final_st)
}

fn words64_bytes_to_be32_left(st: &[Word64Rep; 8]) -> [Var; 32] {
    std::array::from_fn(|i| match st[i / 8] {
        Word64Rep::Bytes { vars, .. } => vars[7 - (i % 8)],
        _ => unreachable!("FinalLeft32Bytes must produce Word64Rep::Bytes for words 0..4"),
    })
}

/// Precomputed dynamic HMAC-SHA512 key midstates `(SHA512(IV, ipad(key)), SHA512(IV, opad(key)))`.
/// Computing this ONCE per chain code amortizes 2 of the 4 HMAC-SHA512 compressions across `N` children!
#[derive(Clone, Copy)]
pub struct HmacSha512KeyMidstate {
    inner_mid: [Word64Rep; 8],
    outer_mid: [Word64Rep; 8],
}

/// Precompute `inner_mid` and `outer_mid` for a dynamic 32-byte HMAC-SHA512 key (`2` SHA-512 compressions).
pub fn gadget_hmac_sha512_precompute_key32_midstates(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    id_hmac_xor: u32,
    key_32: &[Var; 32],
) -> HmacSha512KeyMidstate {
    let iv_const: [Word64Rep; 8] = std::array::from_fn(|i| Word64Rep::Const(SHA512_IV[i]));
    let mut ipad = [ByteInput::Const(0x36); 128];
    let mut opad = [ByteInput::Const(0x5c); 128];
    for i in 0..32 {
        let kb = cs.z[key_32[i]].0;
        let ip_v = cs.alloc_witness(Fp::new(kb ^ 0x36));
        let op_v = cs.alloc_witness(Fp::new(kb ^ 0x5c));
        cs.add_lookup(
            id_hmac_xor,
            vec![LinearComb::var(key_32[i]), LinearComb::var(ip_v), LinearComb::var(op_v)],
        );
        ipad[i] = ByteInput::Dyn(ip_v);
        opad[i] = ByteInput::Dyn(op_v);
    }
    let ipad_w = parse_block128_to_words64(cs, sched, &ipad);
    let inner_mid = gadget_sha512_compress_bitgkr(
        cs, sched, id_byte, &iv_const, &ipad_w, Sha512OutKind::Midstate,
    );
    let opad_w = parse_block128_to_words64(cs, sched, &opad);
    let outer_mid = gadget_sha512_compress_bitgkr(
        cs, sched, id_byte, &iv_const, &opad_w, Sha512OutKind::Midstate,
    );
    HmacSha512KeyMidstate { inner_mid, outer_mid }
}

/// Boolean-select a `Word64Rep` (`sel = 0 => w0`, `sel = 1 => w1`, `sel ∈ {0, 1}` already enforced).
fn mux_word64_rep(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    sel: Var,
    w0: Word64Rep,
    w1: Word64Rep,
) -> Word64Rep {
    let sel_is_one = cs.z[sel].0 == 1;
    let mux_var = |cs: &mut ConstraintSystem, a: Var, b: Var| -> Var {
        let v = if sel_is_one { cs.z[b] } else { cs.z[a] };
        let out = cs.alloc_witness(v);
        // sel * (b - a) == out - a
        let mut diff = LinearComb::var(b);
        diff.add_term(a, -Fp::ONE);
        let mut rhs = LinearComb::var(out);
        rhs.add_term(a, -Fp::ONE);
        cs.enforce(LinearComb::var(sel), diff, rhs);
        out
    };
    match (w0, w1) {
        (
            Word64Rep::Limbs3 { start_var: s0, val: v0, .. },
            Word64Rep::Limbs3 { start_var: s1, val: v1, .. },
        ) => {
            let base_pub = 1 + cs.num_pub;
            let word_id = sched.words512_priv_start.len() as u32;
            let start_var = mux_var(cs, s0, s1);
            for l in 1..22usize {
                let v = mux_var(cs, s0 + l, s1 + l);
                debug_assert_eq!(v, start_var + l);
            }
            sched.words512_priv_start.push((start_var - base_pub) as u32);
            Word64Rep::Limbs3 {
                word_id,
                start_var,
                val: if sel_is_one { v1 } else { v0 },
            }
        }
        (
            Word64Rep::Bytes { vars: b0, val: v0 },
            Word64Rep::Bytes { vars: b1, val: v1 },
        ) => {
            let vars = std::array::from_fn(|i| mux_var(cs, b0[i], b1[i]));
            Word64Rep::Bytes {
                vars,
                val: if sel_is_one { v1 } else { v0 },
            }
        }
        _ => unreachable!("mux_word64_rep requires matching Midstate representations"),
    }
}

/// Boolean-select between two precomputed `HmacSha512KeyMidstate`s (for mixed `change ∈ {0, 1}` batches!).
pub fn mux_hmac_sha512_midstates(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    sel: Var,
    m0: &HmacSha512KeyMidstate,
    m1: &HmacSha512KeyMidstate,
) -> HmacSha512KeyMidstate {
    HmacSha512KeyMidstate {
        inner_mid: std::array::from_fn(|i| mux_word64_rep(cs, sched, sel, m0.inner_mid[i], m1.inner_mid[i])),
        outer_mid: std::array::from_fn(|i| mux_word64_rep(cs, sched, sel, m0.outer_mid[i], m1.outer_mid[i])),
    }
}

/// Evaluate `HMAC-SHA512` using precomputed dynamic key midstates (`ONLY 2` SHA-512 compressions!).
/// When `need_ir = false`, skips unused `I_R` feed-forward (saving 44 priv vars, 32 lookups, 24 R1CS).
pub fn gadget_hmac_sha512_with_dyn_midstates_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    mid: &HmacSha512KeyMidstate,
    msg_bytes: &[Var],
    need_ir: bool,
) -> ([Var; 32], Option<[Var; 32]>) {
    assert!(msg_bytes.len() <= 111);
    let inner_bits: u128 = (128 + msg_bytes.len() as u128) * 8;
    let inner_len_be = inner_bits.to_be_bytes();
    let mut inner_blk = [ByteInput::Const(0); 128];
    for (i, &mv) in msg_bytes.iter().enumerate() {
        inner_blk[i] = ByteInput::Dyn(mv);
    }
    inner_blk[msg_bytes.len()] = ByteInput::Const(0x80);
    for i in 0..16 {
        inner_blk[112 + i] = ByteInput::Const(inner_len_be[i]);
    }
    let inner_w = parse_block128_to_words64(cs, sched, &inner_blk);
    let inner_digest = gadget_sha512_compress_bitgkr(
        cs, sched, id_byte, &mid.inner_mid, &inner_w, Sha512OutKind::InnerDigestForOuter,
    );
    let outer_w = outer_words_from_inner_digest(&inner_digest);
    let out_kind = if need_ir {
        Sha512OutKind::FinalBytes
    } else {
        Sha512OutKind::FinalLeft32Bytes
    };
    let final_st = gadget_sha512_compress_bitgkr(
        cs, sched, id_byte, &mid.outer_mid, &outer_w, out_kind,
    );
    let il = words64_bytes_to_be32_left(&final_st);
    let ir = if need_ir {
        let full = words64_bytes_to_be64(&final_st);
        Some(full[32..64].try_into().unwrap())
    } else {
        None
    };
    (il, ir)
}

/// 3-Bit Bit-GKR `HMAC-SHA512(key_32B, msg_37B)` (4 compressions, returns full 64B `(I_L || I_R)`).
pub fn gadget_hmac_sha512_key32_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    id_hmac_xor: u32,
    key_32: &[Var; 32],
    msg_bytes: &[Var],
) -> [Var; 64] {
    let mid = gadget_hmac_sha512_precompute_key32_midstates(cs, sched, id_byte, id_hmac_xor, key_32);
    let (il, ir_opt) = gadget_hmac_sha512_with_dyn_midstates_bitgkr(cs, sched, id_byte, &mid, msg_bytes, true);
    let ir = ir_opt.unwrap();
    let mut out = [0usize; 64];
    out[0..32].copy_from_slice(&il);
    out[32..64].copy_from_slice(&ir);
    out
}

/// 3-Bit Bit-GKR `HMAC-SHA512(key_32B, msg_37B)` returning ONLY `I_L` (`32 B`), trimming unused `I_R`
/// feed-forward on the final BIP-32 derivation hop (`44` priv vars, `32` lookups, `24` R1CS saved!).
pub fn gadget_hmac_sha512_key32_left32_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    id_hmac_xor: u32,
    key_32: &[Var; 32],
    msg_bytes: &[Var],
) -> [Var; 32] {
    let mid = gadget_hmac_sha512_precompute_key32_midstates(cs, sched, id_byte, id_hmac_xor, key_32);
    let (il, _) = gadget_hmac_sha512_with_dyn_midstates_bitgkr(cs, sched, id_byte, &mid, msg_bytes, false);
    il
}

/// Single 64-byte SHA-256 block compression in 3-Bit Bit-GKR with constant folding.
fn gadget_sha256_compress_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    state_in: &[Word32Rep; 8],
    blk: &[ByteInput; 64],
    is_final: bool,
) -> [Word32Rep; 8] {
    // 1. Parse W[0..16] with constant folding
    let mut w_words: Vec<Word32Rep> = Vec::with_capacity(64);
    for i in 0..16usize {
        let mut all_const = true;
        let mut val = 0u32;
        for j in 0..4 {
            match blk[4 * i + (3 - j)] {
                ByteInput::Const(b) => val |= (b as u32) << (8 * j),
                ByteInput::Dyn(_) => { all_const = false; break; }
            }
        }
        if all_const {
            w_words.push(Word32Rep::Const(val));
        } else {
            let le_bytes: [Var; 4] = std::array::from_fn(|j| match blk[4 * i + (3 - j)] {
                ByteInput::Dyn(v) => v,
                ByteInput::Const(b) => {
                    let v = cs.alloc_witness(Fp::new(b as u32));
                    cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(b as u32)));
                    v
                }
            });
            if i == 0 {
                let mut v = 0u32;
                for k in 0..4 { v |= cs.z[le_bytes[k]].0 << (8 * k); }
                w_words.push(Word32Rep::Bytes { vars: le_bytes, val: v });
            } else {
                w_words.push(bridge_bytes32_to_limbs3(cs, sched, le_bytes));
            }
        }
    }

    // 2. Message schedule W[16..64]
    let mut w_eqs: Vec<Option<(BitWordRef, BitWordRef, RhsAddEq)>> = vec![None; 64];
    for i in 16..64usize {
        let w16 = w_words[i - 16];
        let w15 = w_words[i - 15];
        let w7 = w_words[i - 7];
        let w2 = w_words[i - 2];

        let v15 = w15.val();
        let v2 = w2.val();
        let s0 = v15.rotate_right(7) ^ v15.rotate_right(18) ^ (v15 >> 3);
        let s1 = v2.rotate_right(17) ^ v2.rotate_right(19) ^ (v2 >> 10);
        let wi_val = w16.val().wrapping_add(s0).wrapping_add(w7.val()).wrapping_add(s1);

        if matches!(
            (w16, w15, w7, w2),
            (Word32Rep::Const(_), Word32Rep::Const(_), Word32Rep::Const(_), Word32Rep::Const(_))
        ) {
            w_words.push(Word32Rep::Const(wi_val));
            continue;
        }

        let out_w = if i < 62 {
            alloc_word32_limbs3(cs, sched, wi_val)
        } else {
            alloc_word32_bytes(cs, id_byte, wi_val)
        };
        let eq_w = build_rhs_eq32(cs, sched, out_w, &[w16, w7], &[s0, s1], 0);
        w_eqs[i] = Some((w15.bit_ref(), w2.bit_ref(), eq_w));
        w_words.push(out_w);
    }

    // 3. 64 Compression rounds
    let mut a = state_in[0];
    let mut b = state_in[1];
    let mut c = state_in[2];
    let mut d = state_in[3];
    let mut e = state_in[4];
    let mut f = state_in[5];
    let mut g = state_in[6];
    let mut h = state_in[7];

    for i in 0..64usize {
        let ev = e.val(); let fv = f.val(); let gv = g.val();
        let av = a.val(); let bv = b.val(); let cv = c.val();
        let s1 = ev.rotate_right(6) ^ ev.rotate_right(11) ^ ev.rotate_right(25);
        let ch = (ev & fv) ^ ((!ev) & gv);
        let s0 = av.rotate_right(2) ^ av.rotate_right(13) ^ av.rotate_right(22);
        let maj = (av & bv) ^ (av & cv) ^ (bv & cv);
        let t1 = h.val().wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w_words[i].val());
        let e_new_val = d.val().wrapping_add(t1);
        let a_new_val = t1.wrapping_add(s0).wrapping_add(maj);

        let e_new = if i < 63 {
            alloc_word32_limbs3(cs, sched, e_new_val)
        } else {
            alloc_word32_bytes(cs, id_byte, e_new_val)
        };
        let a_new = if i < 63 {
            alloc_word32_limbs3(cs, sched, a_new_val)
        } else {
            alloc_word32_bytes(cs, id_byte, a_new_val)
        };

        let eq_e = build_rhs_eq32(cs, sched, e_new, &[d, h, w_words[i]], &[s1, ch], SHA256_K[i]);
        let eq_a = build_rhs_eq32(cs, sched, a_new, &[h, w_words[i]], &[s1, ch, s0, maj], SHA256_K[i]);
        let (w15_ref, w2_ref, eq_w) = match w_eqs[i].take() {
            Some(x) => x,
            None => (BitWordRef::Zero, BitWordRef::Zero, RhsAddEq::default()),
        };

        sched.rows.push(ShaBitRow {
            is_256: true,
            e: e.bit_ref(),
            f: f.bit_ref(),
            g: g.bit_ref(),
            a: a.bit_ref(),
            b: b.bit_ref(),
            c: c.bit_ref(),
            w15: w15_ref,
            w2: w2_ref,
            eq_e,
            eq_a,
            eq_w,
        });

        h = g; g = f; f = e; e = e_new;
        d = c; c = b; b = a; a = a_new;
    }

    // 4. Feed-forward
    let final_work = [a, b, c, d, e, f, g, h];
    std::array::from_fn(|idx| {
        let sum_val = state_in[idx].val().wrapping_add(final_work[idx].val());
        let want_limbs3 = !is_final && idx != 3 && idx != 7;
        let out_w = if want_limbs3 {
            alloc_word32_limbs3(cs, sched, sum_val)
        } else {
            alloc_word32_bytes(cs, id_byte, sum_val)
        };
        enforce_ff_add32(cs, state_in[idx], final_work[idx], out_w);
        out_w
    })
}

/// Complete 3-Bit Bit-GKR Multi-Block SHA-256 gadget with custom IV (`prefix_bytes` already hashed).
/// Constant-propagates all fixed prefix/padding/length words (zero wasted 3-bit limbs!).
pub fn gadget_sha256_multi_block_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    iv: [u32; 8],
    prefix_bytes: u64,
    msg_bytes: &[Option<Var>],
    const_msg: &[u8],
) -> [Var; 32] {
    assert_eq!(msg_bytes.len(), const_msg.len());
    let total_bits = (prefix_bytes + msg_bytes.len() as u64) * 8;
    let len_be = total_bits.to_be_bytes();
    let padded_len = ((msg_bytes.len() + 9 + 63) / 64) * 64;
    let num_blocks = padded_len / 64;
    let mut padded = vec![ByteInput::Const(0); padded_len];
    for i in 0..msg_bytes.len() {
        padded[i] = match msg_bytes[i] {
            Some(v) => ByteInput::Dyn(v),
            None => ByteInput::Const(const_msg[i]),
        };
    }
    padded[msg_bytes.len()] = ByteInput::Const(0x80);
    for i in 0..8 {
        padded[padded_len - 8 + i] = ByteInput::Const(len_be[i]);
    }

    let mut state: [Word32Rep; 8] = std::array::from_fn(|i| Word32Rep::Const(iv[i]));
    for b_idx in 0..num_blocks {
        let blk: [ByteInput; 64] = std::array::from_fn(|j| padded[b_idx * 64 + j]);
        let is_final = b_idx + 1 == num_blocks;
        state = gadget_sha256_compress_bitgkr(cs, sched, id_byte, &state, &blk, is_final);
    }
    std::array::from_fn(|i| match state[i / 4] {
        Word32Rep::Bytes { vars, .. } => vars[3 - (i % 4)],
        _ => unreachable!(),
    })
}

/// Complete 3-Bit Bit-GKR Single-Block SHA-256 gadget with custom IV (`prefix_bytes` already hashed).
pub fn gadget_sha256_single_block_bitgkr(
    cs: &mut ConstraintSystem,
    sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    iv: [u32; 8],
    prefix_bytes: u64,
    msg_bytes: &[Option<Var>],
    const_msg: &[u8],
) -> [Var; 32] {
    assert!(msg_bytes.len() <= 55);
    gadget_sha256_multi_block_bitgkr(cs, sched, id_byte, iv, prefix_bytes, msg_bytes, const_msg)
}
