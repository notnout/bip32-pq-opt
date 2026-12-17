//! Ultra-Compact Cryptographically Sound 11-bit Limb `secp256k1` R1CS + LogUp Gadgets over KoalaBear `F_p`:
//! - **24 × 11-bit limbs (`Limbs24 = [Var; 24]`, 23×11 + 3 = 256 bits)** — Lean-verifiable zero-overflow mod `KOALA_P`!
//! - **47-point fused polynomial modular multiplication** (`47` R1CS constraints vs `64` for 8-bit, ZERO intermediate fp_add/sub!)
//! - **7-variable fast `< SECP_P` check** (exploiting `SECP_P = 2^256 - (977 + 1024*2048^2)` -> 20 top limbs all `2047`!)
//! - **48-limb `T_G8` LogUp table** (`8,192` rows): enforces all 24+24 canonical limbs in 1 lookup with ZERO extra range checks!
//! - **Exact `Limbs24 -> Limbs32` byte-peeling converter** (only called 4 times in full BIP-86 circuit!)
//! - **8-bit `Limbs32` scalar arithmetic `mod SECP_N`** for BIP-32 CKDpriv key additions.

use crate::koala::Fp;
use crate::r1cs::{ConstraintSystem, LinearComb, LookupTable, Var};
use crate::secp256k1::{
    chord_add_with_slope, fn_add_with_quotient, fp_neg, AffinePoint, WindowedGTable8, SECP_N,
    SECP_P, U256,
};

/// 32 little-endian byte variables (used for SHA-512/256 interfaces and BIP-32 scalar `mod n`).
pub type Limbs32 = [Var; 32];

/// 24 little-endian 11-bit limb variables (`sum_{i=0}^{23} l[i] * 2048^i`, top limb `l[23] ∈ [0..7]`).
pub type Limbs24 = [Var; 24];

#[derive(Clone, Copy, Debug)]
pub struct PointVars11 {
    pub x: Limbs24,
    pub y: Limbs24,
}

#[derive(Clone, Copy, Debug)]
pub struct SecpTableIds {
    /// 8-bit byte range check table (`0..255`, 256 rows).
    pub id_byte: u32,
    /// 11-bit limb range check table (`0..2047`, 2,048 rows).
    pub id_u11: u32,
    /// Fixed-base 8-bit offset-basepoint `G` table (`8,192` rows, 50 cols: `[j, d, x11[0..24], y11[0..24]]`).
    pub id_g8: u32,
}

/// `SECP_P` in 24 little-endian 11-bit limbs: `p[0]=1071, p[1]=2047, p[2]=1023, p[3..23]=2047, p[23]=7`.
pub const SECP_P_11: [u16; 24] = [
    1071, 2047, 1023, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047,
    2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 7,
];

/// Decompose a `U256` into 24 little-endian 11-bit limbs (`limbs[0..23] < 2048`, `limbs[23] < 8`).
#[inline]
pub fn u256_to_limbs11(u: U256) -> [u16; 24] {
    let mut out = [0u16; 24];
    for i in 0..24usize {
        let bit = i * 11;
        let w = bit / 64;
        let off = bit % 64;
        let mut val = (u.0[w] >> off) as u32;
        if off > 53 && w + 1 < 4 {
            val |= (u.0[w + 1] << (64 - off)) as u32;
        }
        let mask = if i < 23 { 0x7FF } else { 0x7 };
        out[i] = (val & mask) as u16;
    }
    out
}

/// Reconstruct `U256` from 24 little-endian 11-bit limbs.
#[inline]
pub fn limbs11_to_u256(l: &[u16; 24]) -> U256 {
    let mut w = [0u64; 4];
    for i in 0..24usize {
        let bit = i * 11;
        let wi = bit / 64;
        let off = bit % 64;
        let v = l[i] as u64;
        w[wi] |= v << off;
        if off > 53 && wi + 1 < 4 {
            w[wi + 1] |= v >> (64 - off);
        }
    }
    U256(w)
}

/// Register the 256-row `T_byte` table (`[b]` for `b ∈ 0..255`).
pub fn register_byte_table(cs: &mut ConstraintSystem) -> u32 {
    let rows: Vec<Vec<Fp>> = (0u32..256).map(|b| vec![Fp::new(b)]).collect();
    let id = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id, "T_byte", rows));
    id
}

/// Register the 2,048-row `T_u11` table (`[v]` for `v ∈ 0..2047`).
pub fn register_u11_table(cs: &mut ConstraintSystem) -> u32 {
    let rows: Vec<Vec<Fp>> = (0u32..2048).map(|v| vec![Fp::new(v)]).collect();
    let id = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id, "T_u11", rows));
    id
}

/// Register the 8,192-row `T_G8` table storing exact 11-bit limbs `[j, d, x_11[0..24], y_11[0..24]]`!
/// Enforces all 48 limb values AND their `< SECP_P` canonical bounds in ONE lookup (ZERO extra `T_u11` lookups!).
pub fn register_g8_table(cs: &mut ConstraintSystem, g_table: &WindowedGTable8) -> u32 {
    let mut rows = Vec::with_capacity(32 * 256);
    for j in 0..32usize {
        for d in 0..256usize {
            let pt = g_table.entries[j][d];
            let xl = u256_to_limbs11(pt.x);
            let yl = u256_to_limbs11(pt.y);
            let mut row = Vec::with_capacity(50);
            row.push(Fp::new(j as u32));
            row.push(Fp::new(d as u32));
            for &v in &xl {
                row.push(Fp::new(v as u32));
            }
            for &v in &yl {
                row.push(Fp::new(v as u32));
            }
            rows.push(row);
        }
    }
    let id = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id, "T_G8", rows));
    id
}

#[inline]
pub fn enforce_byte(cs: &mut ConstraintSystem, id_byte: u32, v: Var) {
    cs.add_lookup(id_byte, vec![LinearComb::var(v)]);
}

#[inline]
pub fn enforce_u11(cs: &mut ConstraintSystem, id_u11: u32, v: Var) {
    cs.add_lookup(id_u11, vec![LinearComb::var(v)]);
}

/// Allocate 24 little-endian 11-bit limbs for `u` and range-check every limb via `T_u11`.
pub fn alloc_u256_limbs11(cs: &mut ConstraintSystem, id_u11: u32, u: U256) -> Limbs24 {
    let l = u256_to_limbs11(u);
    let mut vars = [0usize; 24];
    for i in 0..24 {
        vars[i] = cs.alloc_witness(Fp::new(l[i] as u32));
        enforce_u11(cs, id_u11, vars[i]);
    }
    vars
}

/// Allocate 32 little-endian bytes for `u` and range-check every byte via `T_byte`.
pub fn alloc_u256_bytes(cs: &mut ConstraintSystem, id_byte: u32, u: U256) -> Limbs32 {
    let bytes = u.to_le_bytes();
    let mut vars = [0usize; 32];
    for i in 0..32 {
        vars[i] = cs.alloc_witness(Fp::new(bytes[i] as u32));
        enforce_byte(cs, id_byte, vars[i]);
    }
    vars
}

pub fn eval_limbs32(cs: &ConstraintSystem, limbs: &Limbs32) -> U256 {
    let mut le = [0u8; 32];
    for i in 0..32 {
        let val = cs.z[limbs[i]].0;
        debug_assert!(val < 256);
        le[i] = val as u8;
    }
    let mut be = [0u8; 32];
    for i in 0..32 {
        be[i] = le[31 - i];
    }
    U256::from_be_bytes(&be)
}

pub fn eval_limbs24(cs: &ConstraintSystem, limbs: &Limbs24) -> U256 {
    let mut l = [0u16; 24];
    for i in 0..24 {
        let val = cs.z[limbs[i]].0;
        debug_assert!(val < 2048);
        l[i] = val as u16;
    }
    limbs11_to_u256(&l)
}

/// Exact lossless conversion `Limbs24 (24 × 11-bit) -> Limbs32 (32 × 8-bit)` via bit-peeling!
/// Sound because every accumulator `< 2^19 << KOALA_P` -> exact telescoping integer identity!
pub fn limbs24_to_limbs32(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    id_u11: u32,
    l24: &Limbs24,
) -> Limbs32 {
    let u = eval_limbs24(cs, l24);
    let target_le = u.to_le_bytes();
    let mut out_bytes = [0usize; 32];

    let mut acc_lc = LinearComb::zero();
    let mut acc_val: u32 = 0;
    let mut acc_bits: u32 = 0;
    let mut limb_idx: usize = 0;

    for b in 0..32usize {
        while acc_bits < 8 && limb_idx < 24 {
            let v = l24[limb_idx];
            let shift_mul = 1u32 << acc_bits;
            acc_lc.add_term(v, Fp::new(shift_mul));
            acc_val += cs.z[v].0 * shift_mul;
            acc_bits += if limb_idx < 23 { 11 } else { 3 };
            limb_idx += 1;
        }
        let b_val = acc_val & 0xFF;
        assert_eq!(b_val as u8, target_le[b], "limbs24_to_limbs32 byte {} mismatch", b);
        let b_var = cs.alloc_witness(Fp::new(b_val));
        enforce_byte(cs, id_byte, b_var);
        out_bytes[b] = b_var;

        let rem_val = acc_val >> 8;
        acc_bits -= 8;
        if b < 31 {
            let rem_var = cs.alloc_witness(Fp::new(rem_val));
            // `rem_bits <= 10`, so `T_u11` proves `rem < 2048` and `b_val + 256*rem < 524,288 << KOALA_P`!
            enforce_u11(cs, id_u11, rem_var);
            let mut rhs = LinearComb::var(b_var);
            rhs.add_term(rem_var, Fp::new(256));
            cs.enforce_eq(acc_lc, rhs);
            acc_lc = LinearComb::var(rem_var);
            acc_val = rem_val;
        } else {
            assert_eq!(rem_val, 0);
            cs.enforce_eq(acc_lc, LinearComb::var(b_var));
            acc_lc = LinearComb::zero();
            acc_val = 0;
        }
    }
    out_bytes
}

/// Enforce `u != 0` on 32 bytes in **1 single R1CS constraint**.
pub fn enforce_u256_nonzero(cs: &mut ConstraintSystem, limbs: &Limbs32) {
    let mut sum_lc = LinearComb::zero();
    let mut sum_val = Fp::ZERO;
    for &v in limbs {
        sum_lc.add_term(v, Fp::ONE);
        sum_val += cs.z[v];
    }
    assert!(sum_val != Fp::ZERO, "enforce_u256_nonzero: value is zero!");
    let inv_v = cs.alloc_witness(sum_val.inv());
    cs.enforce(sum_lc, LinearComb::var(inv_v), LinearComb::constant(Fp::ONE));
}

/// Ultra-Compact **7-Variable Canonical `< SECP_P` Check on 11-bit `Limbs24`**!
/// Exploits `SECP_P = 2^256 - (977 + 1024 * 2048^2)` so top 20 limbs `u[3..23]` are all `2047` and `u[23] == 7`:
///   1. `248 + u[23] ∈ T_byte` -> proves `u[23] ∈ [0..7]` (since `u[23] ∈ [0..2047]`!)
///   2. `hi_gap = (7 - u[23]) + sum_{i=3}^{22} (2047 - u[i])` (`0 <= hi_gap <= 40,947 << KOALA_P`)
///   3. `is_hi_max ∈ {0, 1}`, `hi_gap * inv = 1 - is_hi_max` (proves: if `is_hi_max == 0`, then `u < 2^256 - 2^33 < SECP_P`!)
///   4. `u_lo3 + is_hi_max * (977 + 1024*2048^2) < 2^33` checked across ONLY 3 limbs (`u[0], u[1], u[2]`)!
///
/// Saves `56` witness vars & `28` lookups per chord vs 32-byte carry chain!
pub fn enforce_lt_secp_p_11(cs: &mut ConstraintSystem, id_byte: u32, id_u11: u32, u: &Limbs24) {
    // 1. Prove `u[23] <= 7` via ONE linear `T_byte` lookup (`248 + u[23] ∈ [0..255]`!)
    let mut top_chk = LinearComb::var(u[23]);
    top_chk.add_term(0, Fp::new(248));
    cs.add_lookup(id_byte, vec![top_chk]);

    // 2. Compute `hi_gap = (7 - u[23]) + sum_{i=3}^{22} (2047 - u[i])`
    let mut hi_gap_val: u32 = 7u32.checked_sub(cs.z[u[23]].0).expect("u[23] > 7!");
    let mut hi_gap_lc = LinearComb::constant(Fp::new(7 + 20 * 2047));
    hi_gap_lc.add_term(u[23], -Fp::ONE);
    for i in 3..23usize {
        hi_gap_val += 2047 - cs.z[u[i]].0;
        hi_gap_lc.add_term(u[i], -Fp::ONE);
    }

    let is_hi_max_val = if hi_gap_val == 0 { 1u32 } else { 0u32 };
    let is_hi_max = cs.alloc_witness(Fp::new(is_hi_max_val));
    cs.enforce_bool(is_hi_max);

    let inv_val = if hi_gap_val == 0 { Fp::ZERO } else { Fp::new(hi_gap_val).inv() };
    let inv_v = cs.alloc_witness(inv_val);
    let mut one_m_flag = LinearComb::constant(Fp::ONE);
    one_m_flag.add_term(is_hi_max, -Fp::ONE);
    cs.enforce(hi_gap_lc, LinearComb::var(inv_v), one_m_flag);

    // 3. Enforce `u[0..3] + is_hi_max * (977 + 1024 * 2048^2) < 2^33` (3 limbs, 2 bool carries!)
    let u0 = cs.z[u[0]].0;
    let u1 = cs.z[u[1]].0;
    let u2 = cs.z[u[2]].0;

    let s0 = u0 + 977 * is_hi_max_val;
    let out0 = cs.alloc_witness(Fp::new(s0 & 0x7FF));
    let c0 = cs.alloc_witness(Fp::new(s0 >> 11));
    enforce_u11(cs, id_u11, out0);
    cs.enforce_bool(c0);
    let mut lhs0 = LinearComb::var(u[0]);
    lhs0.add_term(is_hi_max, Fp::new(977));
    let mut rhs0 = LinearComb::var(out0);
    rhs0.add_term(c0, Fp::new(2048));
    cs.enforce_eq(lhs0, rhs0);

    let s1 = u1 + (s0 >> 11);
    let out1 = cs.alloc_witness(Fp::new(s1 & 0x7FF));
    let c1 = cs.alloc_witness(Fp::new(s1 >> 11));
    enforce_u11(cs, id_u11, out1);
    cs.enforce_bool(c1);
    let mut lhs1 = LinearComb::var(u[1]);
    lhs1.add_term(c0, Fp::ONE);
    let mut rhs1 = LinearComb::var(out1);
    rhs1.add_term(c1, Fp::new(2048));
    cs.enforce_eq(lhs1, rhs1);

    let s2 = u2 + (s1 >> 11) + 1024 * is_hi_max_val;
    assert!(s2 < 2048, "enforce_lt_secp_p_11 failed: u >= SECP_P!");
    let out2 = cs.alloc_witness(Fp::new(s2));
    enforce_u11(cs, id_u11, out2);
    let mut lhs2 = LinearComb::var(u[2]);
    lhs2.add_term(c1, Fp::ONE);
    lhs2.add_term(is_hi_max, Fp::new(1024));
    cs.enforce_eq(lhs2, LinearComb::var(out2));
}

/// Enforce `u < M` on 32-byte `Limbs32` (used for `< SECP_N` on BIP-32 scalars, only 11 times total!).
pub fn enforce_lt_modulus(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    limbs: &Limbs32,
    comp_le: &[u8; 32],
) {
    let u = eval_limbs32(cs, limbs);
    let u_le = u.to_le_bytes();
    let mut carry_val = 0u32;
    let mut prev_carry_lc = LinearComb::zero();

    for i in 0..32 {
        let sum = (u_le[i] as u32) + (comp_le[i] as u32) + carry_val;
        let out_b = sum & 0xFF;
        let next_c = sum >> 8;
        let out_v = cs.alloc_witness(Fp::new(out_b));
        enforce_byte(cs, id_byte, out_v);

        let mut lhs = LinearComb::var(limbs[i]);
        if comp_le[i] != 0 {
            lhs.add_term(0, Fp::new(comp_le[i] as u32));
        }
        lhs.add_lc(&prev_carry_lc, Fp::ONE);

        if i < 31 {
            let c_v = cs.alloc_witness(Fp::new(next_c));
            cs.enforce_bool(c_v);
            let mut rhs = LinearComb::var(out_v);
            rhs.add_term(c_v, Fp::new(256));
            cs.enforce_eq(lhs, rhs);
            prev_carry_lc = LinearComb::var(c_v);
            carry_val = next_c;
        } else {
            assert_eq!(next_c, 0, "enforce_lt_modulus failed: u >= M!");
            cs.enforce_eq(lhs, LinearComb::var(out_v));
        }
    }
}

pub fn secp_n_comp_le() -> [u8; 32] {
    let (diff, _) = U256::ZERO.sub_borrow(&SECP_N);
    diff.to_le_bytes()
}

pub fn enforce_lt_secp_n(cs: &mut ConstraintSystem, id_byte: u32, limbs: &Limbs32) {
    enforce_lt_modulus(cs, id_byte, limbs, &secp_n_comp_le());
}

/// Exact modular addition `r = (a + b) mod M` on 32-byte `Limbs32` (for BIP-32 scalar addition `mod SECP_N`).
pub fn gadget_mod_add(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    a: &Limbs32,
    b: &Limbs32,
    mod_u: U256,
    mod_comp_le: &[u8; 32],
) -> Limbs32 {
    let av = eval_limbs32(cs, a);
    let bv = eval_limbs32(cs, b);
    let (sum_u, ov) = av.add_carry(&bv);
    let (rv, q_bit) = if ov || sum_u.ge(&mod_u) {
        (sum_u.sub_borrow(&mod_u).0, 1u32)
    } else {
        (sum_u, 0u32)
    };

    let r = alloc_u256_bytes(cs, id_byte, rv);
    enforce_lt_modulus(cs, id_byte, &r, mod_comp_le);
    let q_v = cs.alloc_witness(Fp::new(q_bit));
    cs.enforce_bool(q_v);

    let a_le = av.to_le_bytes();
    let b_le = bv.to_le_bytes();
    let r_le = rv.to_le_bytes();
    let m_le = mod_u.to_le_bytes();

    let mut c_val: i32 = 0;
    let mut prev_c_lc = LinearComb::zero();
    for i in 0..32 {
        let diff = (a_le[i] as i32) + (b_le[i] as i32)
            - (q_bit as i32) * (m_le[i] as i32)
            - (r_le[i] as i32)
            + c_val;
        assert_eq!(diff.rem_euclid(256), 0);
        let next_c = diff.div_euclid(256);
        assert!((-1..=1).contains(&next_c));

        let mut lhs = LinearComb::var(a[i]);
        lhs.add_term(b[i], Fp::ONE);
        if m_le[i] != 0 {
            lhs.add_term(q_v, -Fp::new(m_le[i] as u32));
        }
        lhs.add_term(r[i], -Fp::ONE);
        lhs.add_lc(&prev_c_lc, Fp::ONE);

        if i < 31 {
            let cp1 = cs.alloc_witness(Fp::new((next_c + 1) as u32));
            let mut cm1 = LinearComb::var(cp1);
            cm1.add_term(0, -Fp::ONE);
            let t = cs.alloc_witness(Fp::new(((next_c + 1) * next_c) as u32));
            cs.enforce(LinearComb::var(cp1), cm1, LinearComb::var(t));
            let mut cm2 = LinearComb::var(cp1);
            cm2.add_term(0, -Fp::TWO);
            cs.enforce(LinearComb::var(t), cm2, LinearComb::zero());

            let mut next_c_lc = LinearComb::var(cp1);
            next_c_lc.add_term(0, -Fp::ONE);
            let mut rhs = LinearComb::zero();
            rhs.add_lc(&next_c_lc, Fp::new(256));
            cs.enforce_eq(lhs, rhs);
            prev_carry_lc_assign(&mut prev_c_lc, next_c_lc);
            c_val = next_c;
        } else {
            assert_eq!(next_c, 0);
            cs.enforce_eq(lhs, LinearComb::zero());
        }
    }
    r
}

#[inline]
fn prev_carry_lc_assign(dst: &mut LinearComb, src: LinearComb) {
    *dst = src;
}

/// **47-Point Exact Polynomial Identity `mod SECP_P` on 11-bit `Limbs24`**!
/// Enforces `a_val * b_val ≡ rhs_val (mod SECP_P)` with **ONLY 47 R1CS constraints**,
/// **24 quotient limbs**, and **46 carries** (strict `< KOALA_P / 2` even for adversarial witnesses!).
///
/// Exact identity: `A(X)*B(X) - RHS(X) + 32*X^23*P(X) - Q_shifted(X)*P(X) = (2048 - X) * C(X)`
/// where `Q_BIAS = 4 * 2^256 = 32 * 2048^23` guarantees `0 <= Q_shifted < 64 * 2048^23 < 2048^24`!
fn enforce_fp_mul_fused_lc_11(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    id_u11: u32,
    a_lcs: &[LinearComb; 24],
    a_i64: &[i64; 24],
    b_lcs: &[LinearComb; 24],
    b_i64: &[i64; 24],
    rhs_lcs: &[LinearComb; 24],
    rhs_i64: &[i64; 24],
) {
    // 1. Exact degree-46 polynomial `D_biased(X) = A(X)*B(X) - RHS(X) + 32*X^23*P(X)`
    let mut d_biased = [0i64; 47];
    for i in 0..24 {
        for j in 0..24 {
            d_biased[i + j] += a_i64[i] * b_i64[j];
        }
        d_biased[i] -= rhs_i64[i];
    }
    for j in 0..24 {
        d_biased[23 + j] += 32 * (SECP_P_11[j] as i64);
    }

    // 2. Propagate base-2048 carries to obtain exact nonnegative 47-limb integer `V = sum v_11[k] * 2048^k`!
    let mut v_11 = [0u16; 47];
    let mut cy: i64 = 0;
    for k in 0..47 {
        let tot = d_biased[k] + cy;
        v_11[k] = tot.rem_euclid(2048) as u16;
        cy = tot.div_euclid(2048);
    }
    assert_eq!(cy, 0, "11-bit fused bias overflow: top carry {}", cy);

    // Pack 47 × 11-bit limbs (517 bits) into 9 little-endian `u64` words!
    let mut v_words = [0u64; 9];
    for k in 0..47usize {
        let bit = k * 11;
        let w = bit / 64;
        let off = bit % 64;
        let val = v_11[k] as u64;
        v_words[w] |= val << off;
        if off > 53 && w + 1 < 9 {
            v_words[w + 1] |= val >> (64 - off);
        }
    }

    // Exact division of `V = v_lo (4 words) + v_hi (5 words) * 2^256` by `SECP_P = 2^256 - COMP`
    let v_lo = U256([v_words[0], v_words[1], v_words[2], v_words[3]]);
    let mut q_words = [v_words[4], v_words[5], v_words[6], v_words[7], v_words[8]];
    const COMP: u128 = 0x1000003D1;
    let mut rem = [0u64; 6];
    let mut rcy = 0u128;
    for i in 0..4 {
        let s = (v_lo.0[i] as u128) + (q_words[i] as u128) * COMP + rcy;
        rem[i] = s as u64;
        rcy = s >> 64;
    }
    let s4 = (q_words[4] as u128) * COMP + rcy;
    rem[4] = s4 as u64;
    rem[5] = (s4 >> 64) as u64;

    while rem[4] != 0 || rem[5] != 0 {
        let add_q_lo = rem[4];
        let add_q_hi = rem[5];
        rem[4] = 0;
        rem[5] = 0;
        let mut qc = add_q_lo as u128;
        let q0 = (q_words[0] as u128) + qc; q_words[0] = q0 as u64; qc = (q0 >> 64) + (add_q_hi as u128);
        for w in 1..5 {
            let qw = (q_words[w] as u128) + qc; q_words[w] = qw as u64; qc = qw >> 64;
        }
        assert_eq!(qc, 0);
        let p0 = (add_q_lo as u128) * COMP;
        let p1 = (add_q_hi as u128) * COMP;
        let mut rc = 0u128;
        let r0 = (rem[0] as u128) + (p0 & 0xFFFFFFFFFFFFFFFF) + rc; rem[0] = r0 as u64; rc = r0 >> 64;
        let r1 = (rem[1] as u128) + (p0 >> 64) + (p1 & 0xFFFFFFFFFFFFFFFF) + rc; rem[1] = r1 as u64; rc = r1 >> 64;
        let r2 = (rem[2] as u128) + (p1 >> 64) + rc; rem[2] = r2 as u64; rc = r2 >> 64;
        let r3 = (rem[3] as u128) + rc; rem[3] = r3 as u64; rc = r3 >> 64;
        rem[4] = rc as u64;
    }

    let mut r_u = U256([rem[0], rem[1], rem[2], rem[3]]);
    while r_u.ge(&SECP_P) {
        r_u = r_u.sub_borrow(&SECP_P).0;
        let mut qc = 1u128;
        for w in 0..5 {
            let qw = (q_words[w] as u128) + qc; q_words[w] = qw as u64; qc = qw >> 64;
        }
    }
    assert!(r_u.is_zero(), "enforce_fp_mul_fused_lc_11: non-zero remainder mod SECP_P!");
    assert!(q_words[4] < 32, "q_shifted exceeded 24 × 11-bit limbs!");

    // 3. Extract 24 × 11-bit limbs of `q_shifted` (`q_11[0..23] < 2048`, `q_11[23] < 256`!)
    let mut q_11 = [0u16; 24];
    for i in 0..24usize {
        let bit = i * 11;
        let w = bit / 64;
        let off = bit % 64;
        let mut val = (q_words[w] >> off) as u32;
        if off > 53 && w + 1 < 5 {
            val |= (q_words[w + 1] << (64 - off)) as u32;
        }
        q_11[i] = (val & 0x7FF) as u16;
    }
    assert!(q_11[23] < 256);

    let mut q_vars = [0usize; 24];
    for i in 0..23 {
        q_vars[i] = cs.alloc_witness(Fp::new(q_11[i] as u32));
        enforce_u11(cs, id_u11, q_vars[i]);
    }
    q_vars[23] = cs.alloc_witness(Fp::new(q_11[23] as u32));
    enforce_byte(cs, id_byte, q_vars[23]);

    // 4. Exact base-2048 carries `c[0..46]`
    let mut carries_i64 = [0i64; 46];
    let mut c_prev = 0i64;
    for k in 0..47usize {
        let mut diff = d_biased[k];
        let i_lo = k.saturating_sub(23);
        let i_hi = k.min(23);
        for i in i_lo..=i_hi {
            let j = k - i;
            diff -= (q_11[i] as i64) * (SECP_P_11[j] as i64);
        }
        let tot = diff + c_prev;
        assert_eq!(tot.rem_euclid(2048), 0);
        let c_next = tot.div_euclid(2048);
        if k < 46 {
            assert!(c_next.abs() < 131072, "11-bit fused carry {} out of range: {}", k, c_next);
            carries_i64[k] = c_next;
            c_prev = c_next;
        } else {
            assert_eq!(c_next, 0, "final 11-bit carry must be 0!");
        }
    }

    // 5. Allocate biased carries:
    //    - `k = 0..45`: `c_k + 131072 = lo (T_u11) + 2048 * hi (T_byte)` -> 2 vars, strict `< KOALA_P/2`!
    //    - `k = 45`: `|c_45| < 1024` -> `c_45 + 1024` fits in 1 SINGLE `T_u11` variable!
    let mut carry_lo = [0usize; 45];
    let mut carry_hi = [0usize; 45];
    for k in 0..45 {
        let shifted = (carries_i64[k] + 131072) as u32;
        let lo = cs.alloc_witness(Fp::new(shifted & 0x7FF));
        let hi = cs.alloc_witness(Fp::new(shifted >> 11));
        enforce_u11(cs, id_u11, lo);
        enforce_byte(cs, id_byte, hi);
        carry_lo[k] = lo;
        carry_hi[k] = hi;
    }
    assert!(carries_i64[45].abs() < 1024, "top carry c_45 out of 11-bit range: {}", carries_i64[45]);
    let c45_var = cs.alloc_witness(Fp::new((carries_i64[45] + 1024) as u32));
    enforce_u11(cs, id_u11, c45_var);

    // 6. Enforce exact degree-46 polynomial identity at 47 points `x = 0 .. 46`!
    let fp2048 = Fp::new(2048);
    let fp_bias = Fp::new(131072);
    let fp_bias45 = Fp::new(1024);
    for x_u32 in 0u32..47 {
        let x = Fp::new(x_u32);
        let mut x_pow = Fp::ONE;
        let mut a_eval = LinearComb::zero();
        let mut b_eval = LinearComb::zero();
        let mut rhs_eval = LinearComb::zero();
        let mut q_eval = LinearComb::zero();
        let mut p_eval = Fp::ZERO;
        let mut x23 = Fp::ONE;
        for i in 0..24 {
            a_eval.add_lc(&a_lcs[i], x_pow);
            b_eval.add_lc(&b_lcs[i], x_pow);
            rhs_eval.add_lc(&rhs_lcs[i], x_pow);
            q_eval.add_term(q_vars[i], x_pow);
            p_eval += Fp::new(SECP_P_11[i] as u32) * x_pow;
            if i == 23 {
                x23 = x_pow;
            }
            x_pow *= x;
        }
        let q_const = -(x23 * Fp::new(32)) * p_eval;
        let factor = Fp::new(2048 - x_u32);

        let mut target = LinearComb::zero();
        target.add_lc(&q_eval, p_eval);
        target.add_lc(&rhs_eval, Fp::ONE);

        let mut cx_pow = Fp::ONE;
        let mut cx_sum = Fp::ZERO;
        for k in 0..45 {
            let f_cx = factor * cx_pow;
            target.add_term(carry_lo[k], f_cx);
            target.add_term(carry_hi[k], f_cx * fp2048);
            cx_sum += cx_pow;
            cx_pow *= x;
        }
        let f_cx45 = factor * cx_pow;
        target.add_term(c45_var, f_cx45);
        target.add_term(0, q_const - factor * fp_bias * cx_sum - f_cx45 * fp_bias45);
        cs.enforce(a_eval, b_eval, target);
    }
}

/// Enforce `x1 != x2` on 24 × 11-bit limbs (`0 <= sum (x2[i]-x1[i])^2 <= 24 * 2047^2 = 100.5M << KOALA_P`!).
fn enforce_limbs24_distinct(
    cs: &mut ConstraintSystem,
    x1_lcs: &[LinearComb; 24],
    x2_lcs: &[LinearComb; 24],
) {
    let mut sq_sum_lc = LinearComb::zero();
    let mut sq_sum_val = Fp::ZERO;
    for i in 0..24 {
        let mut diff_lc = x2_lcs[i].clone();
        diff_lc.add_lc(&x1_lcs[i], -Fp::ONE);
        let d_val = x2_lcs[i].eval(&cs.z) - x1_lcs[i].eval(&cs.z);
        let d_sq = d_val * d_val;
        let sq_v = cs.alloc_witness(d_sq);
        cs.enforce(diff_lc.clone(), diff_lc, LinearComb::var(sq_v));
        sq_sum_lc.add_term(sq_v, Fp::ONE);
        sq_sum_val += d_sq;
    }
    assert!(sq_sum_val != Fp::ZERO, "chord_add collision: x1 == x2!");
    let inv_v = cs.alloc_witness(sq_sum_val.inv());
    cs.enforce(sq_sum_lc, LinearComb::var(inv_v), LinearComb::constant(Fp::ONE));
}

/// FUSED 11-bit Affine Chord Addition `p3 = p1 + p2` (supports constant `p1`/`p2` with ZERO extra witness vars!).
fn gadget_chord_add_11_lcs(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    id_u11: u32,
    p1_x: &[LinearComb; 24],
    p1_y: &[LinearComb; 24],
    pt1: AffinePoint,
    p2_x: &[LinearComb; 24],
    p2_y: &[LinearComb; 24],
    pt2: AffinePoint,
) -> PointVars11 {
    let (pt3, lam_val) = chord_add_with_slope(pt1, pt2);

    // 1. x1 != x2
    enforce_limbs24_distinct(cs, p1_x, p2_x);

    // 2. Allocate `lam`, `x3`, `y3` as 24 × 11-bit limbs + canonical `< SECP_P` on `x3`!
    let lam = alloc_u256_limbs11(cs, id_u11, lam_val);
    let x3 = alloc_u256_limbs11(cs, id_u11, pt3.x);
    let y3 = alloc_u256_limbs11(cs, id_u11, pt3.y);
    enforce_lt_secp_p_11(cs, id_byte, id_u11, &x3);

    let to_i64 = |u: U256| -> [i64; 24] {
        let l = u256_to_limbs11(u);
        std::array::from_fn(|i| l[i] as i64)
    };
    let to_lcs = |v: &Limbs24| -> [LinearComb; 24] { std::array::from_fn(|i| LinearComb::var(v[i])) };

    let lam_lc = to_lcs(&lam); let lam_i = to_i64(lam_val);
    let x1_i = to_i64(pt1.x); let y1_i = to_i64(pt1.y);
    let x2_i = to_i64(pt2.x); let y2_i = to_i64(pt2.y);
    let x3_i = to_i64(pt3.x); let y3_i = to_i64(pt3.y);

    // 3. lam * (x2 - x1) ≡ (y2 - y1) (mod p)
    let dx_lc: [LinearComb; 24] = std::array::from_fn(|i| {
        let mut lc = p2_x[i].clone(); lc.add_lc(&p1_x[i], -Fp::ONE); lc
    });
    let dx_i: [i64; 24] = std::array::from_fn(|i| x2_i[i] - x1_i[i]);
    let dy_lc: [LinearComb; 24] = std::array::from_fn(|i| {
        let mut lc = p2_y[i].clone(); lc.add_lc(&p1_y[i], -Fp::ONE); lc
    });
    let dy_i: [i64; 24] = std::array::from_fn(|i| y2_i[i] - y1_i[i]);
    enforce_fp_mul_fused_lc_11(cs, id_byte, id_u11, &lam_lc, &lam_i, &dx_lc, &dx_i, &dy_lc, &dy_i);

    // 4. lam * lam ≡ (x3 + x1 + x2) (mod p)
    let xsum_lc: [LinearComb; 24] = std::array::from_fn(|i| {
        let mut lc = LinearComb::var(x3[i]);
        lc.add_lc(&p1_x[i], Fp::ONE);
        lc.add_lc(&p2_x[i], Fp::ONE);
        lc
    });
    let xsum_i: [i64; 24] = std::array::from_fn(|i| x3_i[i] + x1_i[i] + x2_i[i]);
    enforce_fp_mul_fused_lc_11(cs, id_byte, id_u11, &lam_lc, &lam_i, &lam_lc, &lam_i, &xsum_lc, &xsum_i);

    // 5. lam * (x1 - x3) ≡ (y3 + y1) (mod p)
    let x1mx3_lc: [LinearComb; 24] = std::array::from_fn(|i| {
        let mut lc = p1_x[i].clone(); lc.add_term(x3[i], -Fp::ONE); lc
    });
    let x1mx3_i: [i64; 24] = std::array::from_fn(|i| x1_i[i] - x3_i[i]);
    let y3py1_lc: [LinearComb; 24] = std::array::from_fn(|i| {
        let mut lc = LinearComb::var(y3[i]); lc.add_lc(&p1_y[i], Fp::ONE); lc
    });
    let y3py1_i: [i64; 24] = std::array::from_fn(|i| y3_i[i] + y1_i[i]);
    enforce_fp_mul_fused_lc_11(cs, id_byte, id_u11, &lam_lc, &lam_i, &x1mx3_lc, &x1mx3_i, &y3py1_lc, &y3py1_i);

    PointVars11 { x: x3, y: y3 }
}

fn const_u256_to_lcs11(u: U256) -> [LinearComb; 24] {
    let l = u256_to_limbs11(u);
    std::array::from_fn(|i| LinearComb::constant(Fp::new(l[i] as u32)))
}

fn vars_to_lcs11(v: &Limbs24) -> [LinearComb; 24] {
    std::array::from_fn(|i| LinearComb::var(v[i]))
}

/// Fixed-base 8-bit offset-basepoint scalar multiplication `start + k * G` (or `k * G` if `start = None`)!
/// Uses **11-bit `Limbs24`**, **48-limb `T_G8`** (ZERO extra range checks on table reads!), and **constant offset/cancel**!
pub fn gadget_fixed_base_mul_add(
    cs: &mut ConstraintSystem,
    tids: SecpTableIds,
    g_table: &WindowedGTable8,
    start: Option<PointVars11>,
    k_limbs: &Limbs32,
) -> PointVars11 {
    let off_x = const_u256_to_lcs11(g_table.offset.x);
    let off_y = const_u256_to_lcs11(g_table.offset.y);
    let can_x = const_u256_to_lcs11(g_table.cancel_offset.x);
    let can_y = const_u256_to_lcs11(g_table.cancel_offset.y);

    let (mut acc_x, mut acc_y, mut acc_pt) = match start {
        None => (off_x, off_y, g_table.offset),
        Some(s) => {
            let s_pt = AffinePoint { x: eval_limbs24(cs, &s.x), y: eval_limbs24(cs, &s.y) };
            let sx = vars_to_lcs11(&s.x);
            let sy = vars_to_lcs11(&s.y);
            let p = gadget_chord_add_11_lcs(cs, tids.id_byte, tids.id_u11, &sx, &sy, s_pt, &off_x, &off_y, g_table.offset);
            let pt = AffinePoint { x: eval_limbs24(cs, &p.x), y: eval_limbs24(cs, &p.y) };
            (vars_to_lcs11(&p.x), vars_to_lcs11(&p.y), pt)
        }
    };

    for j in 0..32usize {
        let d_var = k_limbs[j];
        let d_val = cs.z[d_var].0 as usize;
        let pt = g_table.entries[j][d_val];
        let xl = u256_to_limbs11(pt.x);
        let yl = u256_to_limbs11(pt.y);

        // Allocate 24+24 limbs WITHOUT extra `T_u11` lookups — `T_G8` enforces all 48 exact limbs directly!
        let mut tab_x = [0usize; 24];
        let mut tab_y = [0usize; 24];
        let mut cols = Vec::with_capacity(50);
        cols.push(LinearComb::constant(Fp::new(j as u32)));
        cols.push(LinearComb::var(d_var));
        for i in 0..24 {
            tab_x[i] = cs.alloc_witness(Fp::new(xl[i] as u32));
            cols.push(LinearComb::var(tab_x[i]));
        }
        for i in 0..24 {
            tab_y[i] = cs.alloc_witness(Fp::new(yl[i] as u32));
            cols.push(LinearComb::var(tab_y[i]));
        }
        cs.add_lookup(tids.id_g8, cols);

        let tx_lc = vars_to_lcs11(&tab_x);
        let ty_lc = vars_to_lcs11(&tab_y);
        let next = gadget_chord_add_11_lcs(cs, tids.id_byte, tids.id_u11, &acc_x, &acc_y, acc_pt, &tx_lc, &ty_lc, pt);
        acc_pt = AffinePoint { x: eval_limbs24(cs, &next.x), y: eval_limbs24(cs, &next.y) };
        acc_x = vars_to_lcs11(&next.x);
        acc_y = vars_to_lcs11(&next.y);
    }

    let res = gadget_chord_add_11_lcs(cs, tids.id_byte, tids.id_u11, &acc_x, &acc_y, acc_pt, &can_x, &can_y, g_table.cancel_offset);
    enforce_lt_secp_p_11(cs, tids.id_byte, tids.id_u11, &res.y);
    res
}

/// Extract parity bit `y_is_odd ∈ {0, 1}` of `Limbs24` `y[0]` (proven by `y[0] = 2 * hi10 + odd`, `hi10 ∈ T_u11`)!
/// Sound because `2 * hi10 + odd <= 2 * 2047 + 1 = 4095 << KOALA_P` -> exact integer equality!
pub fn gadget_y_parity_11(cs: &mut ConstraintSystem, id_u11: u32, y_lsb: Var) -> Var {
    let val = cs.z[y_lsb].0;
    let odd = val & 1;
    let hi = val >> 1;
    let odd_v = cs.alloc_witness(Fp::new(odd));
    cs.enforce_bool(odd_v);
    let hi_v = cs.alloc_witness(Fp::new(hi));
    enforce_u11(cs, id_u11, hi_v);
    let mut rhs = LinearComb::scaled_var(hi_v, Fp::TWO);
    rhs.add_term(odd_v, Fp::ONE);
    cs.enforce_eq(LinearComb::var(y_lsb), rhs);
    odd_v
}

/// BIP-86 even-`y` normalization on 11-bit `PointVars11`!
/// Computes `y_neg = SECP_P - y` directly in 11-bit limbs (`y + y_neg == SECP_P`) and muxes via `odd`!
pub fn gadget_normalize_even_y_11(
    cs: &mut ConstraintSystem,
    id_u11: u32,
    pt: PointVars11,
) -> PointVars11 {
    let odd_v = gadget_y_parity_11(cs, id_u11, pt.y[0]);
    let odd_bit = cs.z[odd_v].0;
    let y_val = eval_limbs24(cs, &pt.y);
    let neg_y_val = fp_neg(y_val);
    let neg_y = alloc_u256_limbs11(cs, id_u11, neg_y_val);

    // Enforce exact `y + neg_y == SECP_P` across 24 × 11-bit limbs (`0 < y < SECP_P`, zero overflow!)
    let mut prev_c: Option<Var> = None;
    let mut c_val = 0u32;
    for i in 0..24 {
        let sum = cs.z[pt.y[i]].0 + cs.z[neg_y[i]].0 + c_val;
        let next_c = (sum - SECP_P_11[i] as u32) / 2048;
        assert_eq!(sum, SECP_P_11[i] as u32 + 2048 * next_c);
        let mut lhs = LinearComb::var(pt.y[i]);
        lhs.add_term(neg_y[i], Fp::ONE);
        if let Some(cv) = prev_c {
            lhs.add_term(cv, Fp::ONE);
        }
        if i < 23 {
            let cv = cs.alloc_witness(Fp::new(next_c));
            cs.enforce_bool(cv);
            let mut rhs = LinearComb::constant(Fp::new(SECP_P_11[i] as u32));
            rhs.add_term(cv, Fp::new(2048));
            cs.enforce_eq(lhs, rhs);
            prev_c = Some(cv);
            c_val = next_c;
        } else {
            assert_eq!(next_c, 0);
            cs.enforce_eq(lhs, LinearComb::constant(Fp::new(SECP_P_11[23] as u32)));
        }
    }

    let out_y_val = if odd_bit == 1 { neg_y_val } else { y_val };
    let out_y = alloc_u256_limbs11(cs, id_u11, out_y_val);
    for i in 0..24 {
        let mut diff_ny = LinearComb::var(neg_y[i]);
        diff_ny.add_term(pt.y[i], -Fp::ONE);
        let mut diff_oy = LinearComb::var(out_y[i]);
        diff_oy.add_term(pt.y[i], -Fp::ONE);
        cs.enforce(LinearComb::var(odd_v), diff_ny, diff_oy);
    }
    PointVars11 { x: pt.x, y: out_y }
}

/// Scalar addition `k_next = (il + k) mod SECP_N` with BIP-32 validity checks (`0 < il < n`, `0 < k_next < n`)!
pub fn gadget_bip32_scalar_add(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    il: &Limbs32,
    k: &Limbs32,
) -> Limbs32 {
    let comp_n = secp_n_comp_le();
    enforce_lt_modulus(cs, id_byte, il, &comp_n);
    enforce_u256_nonzero(cs, il);
    let (expected_next, _) = fn_add_with_quotient(eval_limbs32(cs, il), eval_limbs32(cs, k));
    let k_next = gadget_mod_add(cs, id_byte, il, k, SECP_N, &comp_n);
    debug_assert_eq!(eval_limbs32(cs, &k_next), expected_next);
    enforce_u256_nonzero(cs, &k_next);
    k_next
}
