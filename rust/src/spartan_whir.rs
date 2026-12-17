//! Complete **Zero-Knowledge** Spartan-WHIR + 4-ary LogUp-GKR Prover, Binary Codec & Verifier
//! over KoalaBear `F_p` / `F_{p^5}`!
//!
//! Achieves **true zero-knowledge** (witness-hiding across ALL sumchecks, LogUp-GKR, and WHIR openings):
//!   1. **Gruen `eq`-Factored Chiesa–Forbes–Spooner (CFS17) Separable Masked Sumchecks** across:
//!      - Sumcheck 1 (R1CS Zero-Check, Gruen `eq`-factored degree 2, base-field `Fp` Round 0)
//!      - All `4-ary` & `5-ary` `LogUp-GKR` layers (Gruen `eq`-factored degrees 4 & 5)
//!      - Sumcheck 3 (Batched Linear Reduction, degree 2, base-field `Fp` Round 0)
//!      All mask polynomials are committed inside `poly_w` and verified via Sumcheck 3 / WHIR sparse batching!
//!   2. **Cyclic Cancelling LogUp-GKR Blinding Pairs:** 20 fresh OS-CSPRNG pairs `(+m/(β-r), -m/(β-r))`
//!      spanning all 4 top subtrees (`0↔1, 1↔2, 2↔3, 3↔0`) and all 5 bottom lanes — algebraically sums to 0
//!      while hiding all top fractions, layer claims, and bottom lane evaluations!
//!   3. **Structured 3.125% Subcube Blinding at `log_w = 19` (inspired by $1 + o(1)$ HVZK-WHIR, `ePrint 2026/391`):**
//!      Instead of doubling `poly_w` to `2^20` with 50% randoms, `poly_w` stays at **`log_w = 19` (`2^19 = 524,288`)**,
//!      partitioned into `1,024` slices of `512` `Fp`s, each reserving ONE `16`-element pure OS-CSPRNG `Fp` subcube
//!      (`16,384` structured blinds = `3.125%` overhead, plus all unused tail slots randomized!).
//!      Within slice `c ∈ 0..1024` (`s = c & 3`, `j = c >> 2`), block
//!      `b(c) = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7` and quarter `q(c) = ((c >> 5) + s) & 3`
//!      simultaneously give:
//!        - Round 0 uniform coverage across ALL `32`/`64`/`128` coset residues (`512`/`256`/`128` `Fp` blinds/residue)
//!          and `11,264` independent `Fp` kernel dims orthogonal to `f_1`;
//!        - `1,024` independent `Uniform(F_{p^5})` blinded coordinates in `f_1` covering ALL residues mod `8/16/32`;
//!        - **100% (`n_last / n_last`)** blinded coordinates in `f_last` for `K_prev >= 9`!
//!      Validated by `verify_whir_zk_joint_rank` via BOTH Layer-1 `Fp` kernel Gaussian elimination AND Layer-2
//!      multi-round `F_{p^5}` Gaussian elimination (including `SC3` `poly_w(r_w)`, all coset openings, all WHIR
//!      internal folding sumchecks, all OOD evaluations, and `FinalPoly`) across 16 randomized query/challenge trials!
//!   4. **Single Chained Fiat–Shamir Transcript** across Spartan + LogUp-GKR + WHIR (absorbing `WhirConfig`).

use crate::bitgkr_prover::{
    eval_bitgkr_linear_at_folded, fold_bitgkr_linear_into_dense, prove_sha_bitgkr,
    verify_sha_bitgkr, ScaCfsMask, ScbCfsMask,
};
use crate::koala::{
    bit_reverse, pack_ext_slice, unpack_ext_slice, ExtField, Fp, Fp5, Fp6, Fp7, KOALA_W,
};
use crate::r1cs::ConstraintSystem;
use crate::rng::{zeroize_ext, zeroize_fp, ZkRng};
use crate::sha_bitgkr::{BITGKR_D_BLIND_LEN, BITGKR_LOG_K};
use crate::transcript::Transcript;
use crate::vk::VerifierKey;
use crate::whir_opt::{optimize_whir_exact_wire, Regime, SecurityModel, WhirCandidate};
use crate::whir_pcs::{
    absorb_whir_config, add_univariate_weight, apply_lift_basis, build_pow_eq_table,
    challenge_ood_ext, validate_whir_config, whir_commit, whir_prove_chained_mixed_dense,
    whir_verify_chained_mixed_fused, WhirConfig,
};
use std::thread;
use std::time::Instant;

pub const LOGUP_BOT_K: usize = 5;
const LOGUP_BOT_DEG: usize = LOGUP_BOT_K; // Gruen eq-factored degree 5 (down from 6!)
pub const LOGUP_UP_K: usize = 4;
const LOGUP_UP_DEG: usize = LOGUP_UP_K;   // Gruen eq-factored degree 4 (down from 5!)
const SC1_DEG: usize = 2;                 // Gruen eq-factored degree 2 (down from 3!)

/// Number of reserved blinding buckets (2 at the end of each of the 4 top-subtree quarters = 8 buckets = 40 slots = 20 pairs).
const LOGUP_BLIND_BUCKETS: usize = 8;
const LOGUP_BLIND_PAIRS: usize = 20; // 4 quarters * 5 lanes

/// Number of bottom-layer 5-ary GKR slots (`N_bot >= 16` power of two, reserving 8 blinding buckets).
#[inline]
pub fn logup_gkr_n_bot(l_len: usize, t_len: usize) -> usize {
    let total = l_len + t_len;
    let real_buckets = (total + LOGUP_BOT_K - 1) / LOGUP_BOT_K;
    (real_buckets + LOGUP_BLIND_BUCKETS).next_power_of_two().max(16)
}

/// Top-layer log2 size (`2` for even `m_bot`, `3` for odd `m_bot` -> `4` or `8` fractions in clear).
#[inline]
pub fn logup_gkr_m_top(m_bot: usize) -> usize {
    if (m_bot & 1) == 0 {
        2
    } else {
        3
    }
}

/// Map a flat real LogUp entry index `idx ∈ 0..(L+T)` into `(bucket, lane)` skipping the 2 reserved
/// blinding buckets at the end of each quarter `0..4`!
#[inline]
fn real_entry_to_bucket_lane(idx: usize, n_bot: usize) -> (usize, usize) {
    let q = n_bot / 4;
    let real_per_q = q - 2;
    let raw_b = idx / LOGUP_BOT_K;
    let lane = idx % LOGUP_BOT_K;
    let quarter = raw_b / real_per_q;
    let off = raw_b % real_per_q;
    (quarter * q + off, lane)
}

#[inline]
fn num_threads() -> usize {
    thread::available_parallelism().map(|n| n.get()).unwrap_or(8).min(18)
}

// ============================================================================
// Deterministic Zero-Knowledge `poly_w` Layout & CFS17 Separable Sumcheck Masks
// ============================================================================

/// Exact deterministic `1 + o(1)` subcube blinding layout of `poly_w` (`2^log_w` `Fp`s).
///
/// For production circuits (`log_w >= 19`, `n_w >= 524,288`):
///   - `num_slices = 1,024`, `slice_sz = n_w / 1024` (`512` at `log_w = 19`), `blind_per_slice = 16`,
///     `data_per_slice = slice_sz - 16` (`496` at `log_w = 19` -> `507,904` data slots + `16,384` structured
///     subcube blinds = `3.125%` overhead!).
///   - Slice `c ∈ 0..1024` (`s = c & 3`, `j = c >> 2`) places its `16`-element pure OS-CSPRNG `Fp` subcube at
///     `b(c) * 64 + q(c) * 16` where `b(c) = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7` and `q(c) = ((c >> 5) + s) & 3`.
/// For small self-test circuits (`log_w < 19`):
///   - `num_slices = (n_w / 32).min(256)`, `slice_sz = n_w / num_slices`, `blind_per_slice = slice_sz / 2`.
#[derive(Clone, Debug)]
pub struct ZkPolyLayout {
    pub log_w: u32,
    pub n_w: usize,
    pub deg_gkr: usize,
    pub has_bitgkr: bool,
    pub bitgkr_log_r: usize,
    pub bitgkr_scb_vars: usize,
    pub slice_sz: usize,
    pub blind_per_slice: usize,
    pub data_per_slice: usize,
    pub num_priv: usize,
    pub t_len: usize,
    pub logup_blind_start: usize,
    pub bitgkr_d_blind_start: usize,
    pub sca_mask_start: usize,
    pub scb_mask_start: usize,
    pub log_c: usize,
    pub gkr_mask_starts: Vec<(usize, usize, usize)>, // (start_data_slot, m_layer, deg_layer)
    pub sc1_mask_start: usize,
    pub total_blind_slots: usize,
}

impl ZkPolyLayout {
    pub const SUBCUBE_SLICES: usize = 1024;
    pub const SUBCUBE_BLIND_LEN: usize = 16;
    /// Number of additional zero-sum split summands for `mask_sc1.a0` (`a0 = a0_head + sum(splits)`),
    /// ensuring `K_extra` spans 100% of Round-0 dense SC3-Fusion `g_r(2)` rows with ZERO leakage
    /// across ALL `k_0 <= 8` and ALL field pairs (`Fp5+Fp5`, `Fp5+Fp6`, `Fp6+Fp7`) at 0 extra proof bytes!
    pub const SC1_A0_EXTRA_SPLITS: usize = 19;
    /// Odd stride coprime to `2^8 = 256` (`>= max deg_g = 6`) so split summands cover every mod-`2^k_0` residue.
    pub const SC1_A0_STRIDE: usize = 13;

    #[inline]
    pub fn sc1_a0_split_start(&self, split_idx: usize) -> usize {
        self.sc1_mask_start
            + self.deg_gkr * (1 + self.log_c * SC1_DEG)
            + split_idx * Self::SC1_A0_STRIDE
    }

    pub fn compute(cs: &ConstraintSystem) -> Self {
        Self::compute_for_deg(cs, 5)
    }

    pub fn compute_for_deg(cs: &ConstraintSystem, deg_gkr: usize) -> Self {
        let has_bg = cs.sha_bitgkr.is_active();
        Self::compute_from_dims(
            cs.z.len() - 1 - cs.num_pub,
            cs.total_table_rows(),
            cs.lookups.len(),
            cs.constraints.len(),
            deg_gkr,
            has_bg,
            if has_bg { cs.sha_bitgkr.log_r() } else { 0 },
            if has_bg { cs.sha_bitgkr.scb_vars() } else { 0 },
        )
    }

    pub fn compute_for_vk(vk: &VerifierKey, deg_gkr: usize) -> Self {
        let has_bg = vk.sha_bitgkr.is_active();
        Self::compute_from_dims(
            vk.num_priv,
            vk.total_table_rows,
            vk.num_lookups,
            vk.num_constraints,
            deg_gkr,
            has_bg,
            if has_bg { vk.sha_bitgkr.log_r() } else { 0 },
            if has_bg { vk.sha_bitgkr.scb_vars() } else { 0 },
        )
    }

    pub fn compute_from_dims(
        num_priv: usize,
        t_len: usize,
        l_len: usize,
        num_constraints: usize,
        deg_gkr: usize,
        has_bitgkr: bool,
        bitgkr_log_r: usize,
        bitgkr_scb_vars: usize,
    ) -> Self {
        let log_c = num_constraints.next_power_of_two().max(2).trailing_zeros() as usize;
        let n_bot = logup_gkr_n_bot(l_len, t_len);
        let m_bot = n_bot.trailing_zeros() as usize;
        let m_top = logup_gkr_m_top(m_bot);

        let logup_blind_start = num_priv + t_len;
        let mut cursor = logup_blind_start + LOGUP_BLIND_PAIRS * 2;
        let (bitgkr_d_blind_start, sca_mask_start, scb_mask_start) = if has_bitgkr {
            let d_s = cursor;
            cursor += BITGKR_D_BLIND_LEN;
            let a_s = cursor;
            let sca_ext_len = 1 + bitgkr_log_r * 3 + BITGKR_LOG_K * 4;
            cursor += deg_gkr * sca_ext_len;
            let b_s = cursor;
            let scb_ext_len = 1 + bitgkr_scb_vars * 9;
            cursor += deg_gkr * scb_ext_len;
            (d_s, a_s, b_s)
        } else {
            (0, 0, 0)
        };

        let mut gkr_mask_starts = Vec::new();
        let mut m_cur = m_top;
        while m_cur < m_bot {
            gkr_mask_starts.push((cursor, m_cur, LOGUP_UP_DEG));
            cursor += deg_gkr * (1 + m_cur * LOGUP_UP_DEG);
            m_cur += 2;
        }
        gkr_mask_starts.push((cursor, m_bot, LOGUP_BOT_DEG));
        cursor += deg_gkr * (1 + m_bot * LOGUP_BOT_DEG);

        let sc1_mask_start = cursor;
        let sc1_len = deg_gkr * (1 + log_c * SC1_DEG);
        let sc1_total_len = sc1_len + Self::SC1_A0_EXTRA_SPLITS * Self::SC1_A0_STRIDE;
        let total_data_slots = sc1_mask_start + sc1_total_len;

        let mut log_w = 12u32;
        loop {
            let n_w = 1usize << log_w;
            let (num_slices, slice_sz, blind_per_slice) = if log_w >= 17 {
                (Self::SUBCUBE_SLICES, n_w / Self::SUBCUBE_SLICES, Self::SUBCUBE_BLIND_LEN)
            } else {
                let ns = (n_w / 32).min(256);
                let ssz = n_w / ns;
                (ns, ssz, ssz / 2)
            };
            let data_per_slice = slice_sz - blind_per_slice;
            if total_data_slots <= num_slices * data_per_slice {
                return Self {
                    log_w,
                    n_w,
                    deg_gkr,
                    has_bitgkr,
                    bitgkr_log_r,
                    bitgkr_scb_vars,
                    slice_sz,
                    blind_per_slice,
                    data_per_slice,
                    num_priv,
                    t_len,
                    logup_blind_start,
                    bitgkr_d_blind_start,
                    sca_mask_start,
                    scb_mask_start,
                    log_c,
                    gkr_mask_starts,
                    sc1_mask_start,
                    total_blind_slots: n_w - total_data_slots,
                };
            }
            log_w += 1;
        }
    }

    /// Exact offset within `slice_sz` where the `blind_per_slice` consecutive pure OS-CSPRNG `Fp`
    /// randoms begin for slice `c ∈ 0..num_slices` (`log_w >= 17`).
    /// - `log_w >= 20` (`slice_sz = 2^{log_w - 10}`, `m = (log_w - 14).min(10)` subcube bits):
    ///     10-bit bijection `p(c) = ((c * 613) & 1023) ^ (((c * 613) & 1023) >> 5)`,
    ///     `offset = (p(c) & ((1 << m) - 1)) * 16` — exact uniformity across all Round-0 residues (`k_0 ∈ 4..=8`)
    ///     and decorrelated coverage across `f_1`, `f_2`, and `f_last`!
    /// - `log_w == 19` (`1,024` slices × `512` `Fp`s, `16` blinds/slice -> `507,904` data slots):
    ///     `s = c & 3`, `j = c >> 2`, `b = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7`, `q = ((c >> 5) + s) & 3`.
    /// - `log_w == 18` (`1,024` slices × `256` `Fp`s, `16` blinds/slice -> `245,760` data slots):
    ///     `b = ((c >> 4) + ((c >> 3) & 1) + (c & 3) * (c >> 6) + ((c >> 2) & 3) * (c >> 8)) & 3`,
    ///     `q = ((c & 3) + (c >> 2) + (c >> 6)) & 3`.
    /// - `log_w == 17` (`1,024` slices × `128` `Fp`s, `16` blinds/slice -> `114,688` data slots, `k_0 ∈ 4..=7`):
    ///     `hi = c >> 6`, `q = ((hi & 3) ^ (hi >> 2) ^ (c & 3) ^ ((c >> 2) & 3)) & 3`,
    ///     `b = ((hi ^ (hi >> 1)) ^ (c >> 4) ^ (c >> 5)) & 1`.
    #[inline]
    pub fn subcube_blind_start(log_w: u32, c: usize) -> usize {
        if log_w == 19 {
            let s = c & 3;
            let j = c >> 2;
            let b = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7;
            let q = ((c >> 5) + s) & 3;
            b * 64 + q * 16
        } else if log_w == 18 {
            let b = ((c >> 4) + ((c >> 3) & 1) + (c & 3) * (c >> 6) + ((c >> 2) & 3) * (c >> 8)) & 3;
            let q = ((c & 3) + (c >> 2) + (c >> 6)) & 3;
            b * 64 + q * 16
        } else {
            // `log_w == 17` (`m = 3`) and `log_w >= 20` (`m = (log_w - 14).min(10)`):
            // 10-bit bijection `p(c) = (613*c mod 1024) XOR ((613*c mod 1024) >> 5)` guarantees
            // exact uniformity over all `2^m` subcubes AND full multi-round rank across f_1..f_last!
            let m = ((log_w - 14) as usize).min(10);
            let x = c.wrapping_mul(613) & 1023;
            let p = (x ^ (x >> 5)) & 1023;
            (p & ((1usize << m) - 1)) * 16
        }
    }

    #[inline]
    pub fn blind_start_in_slice(&self, c: usize) -> usize {
        if self.log_w >= 17 {
            Self::subcube_blind_start(self.log_w, c)
        } else {
            (c & 1) * self.blind_per_slice
        }
    }

    /// Map a logical data slot `slot ∈ 0..total_data_slots` to its physical index in `poly_w[0..n_w]`,
    /// cleanly skipping the `blind_per_slice` consecutive pure-random subcube inside every slice `c`!
    #[inline]
    pub fn slot_to_poly_idx(&self, slot: usize) -> usize {
        let c = slot / self.data_per_slice;
        let rem = slot % self.data_per_slice;
        let bs = self.blind_start_in_slice(c);
        let off = if rem < bs { rem } else { rem + self.blind_per_slice };
        c * self.slice_sz + off
    }
}

/// Public helper returning the exact `log_w` required for ZK-blinded `poly_w` (for `deg_gkr = 5`).
pub fn zk_required_log_w(cs: &ConstraintSystem) -> u32 {
    ZkPolyLayout::compute_for_deg(cs, 5).log_w
}

/// Public helper returning the exact `log_w` required for ZK-blinded `poly_w` for any `deg_gkr` (`5` or `6`).
pub fn zk_required_log_w_for_deg(cs: &ConstraintSystem, deg_gkr: usize) -> u32 {
    ZkPolyLayout::compute_for_deg(cs, deg_gkr).log_w
}

/// Chiesa–Forbes–Spooner (CFS17) separable zero-knowledge sumcheck masking polynomial over `E: ExtField`:
/// `R(X_0, ..., X_{m-1}) = a_0 + sum_{i=0}^{m-1} sum_{j=1}^{deg} c_{i, j} * X_i^j`.
struct CfsMask<E: ExtField> {
    m: usize,
    deg: usize,
    a0: E,
    coeffs: Vec<E>, // length `m * deg`
}

impl<E: ExtField> Drop for CfsMask<E> {
    fn drop(&mut self) {
        zeroize_ext(std::slice::from_mut(&mut self.a0));
        zeroize_ext(&mut self.coeffs);
    }
}

impl<E: ExtField> CfsMask<E> {
    fn sample(m: usize, deg: usize, rng: &mut ZkRng) -> Self {
        let a0 = rng.next_ext::<E>();
        let mut coeffs = Vec::with_capacity(m * deg);
        for _ in 0..(m * deg) {
            coeffs.push(rng.next_ext::<E>());
        }
        Self { m, deg, a0, coeffs }
    }

    fn write_to_poly(&self, poly_w: &mut [Fp], layout: &ZkPolyLayout, start_slot: usize) {
        let mut s = start_slot;
        for &c in self.a0.coeffs() {
            poly_w[layout.slot_to_poly_idx(s)] = c;
            s += 1;
        }
        for elem in &self.coeffs {
            for &c in elem.coeffs() {
                poly_w[layout.slot_to_poly_idx(s)] = c;
                s += 1;
            }
        }
    }

    /// Write `mask_sc1` into `poly_w` with `a0` secret-shared across `1 + SC1_A0_EXTRA_SPLITS`
    /// odd-stride slots (`a0 = a0_head + sum(splits)`), eliminating all Round-0 SC3-Fusion `g_r(2)` leakage.
    fn write_to_poly_split_a0(
        &self,
        poly_w: &mut [Fp],
        layout: &ZkPolyLayout,
        start_slot: usize,
        rng: &mut ZkRng,
    ) {
        let mut splits = Vec::with_capacity(ZkPolyLayout::SC1_A0_EXTRA_SPLITS);
        let mut split_sum = E::ZERO;
        for _ in 0..ZkPolyLayout::SC1_A0_EXTRA_SPLITS {
            let v = rng.next_ext::<E>();
            split_sum += v;
            splits.push(v);
        }
        let mut a0_head = self.a0 - split_sum;
        let mut s = start_slot;
        for &c in a0_head.coeffs() {
            poly_w[layout.slot_to_poly_idx(s)] = c;
            s += 1;
        }
        for elem in &self.coeffs {
            for &c in elem.coeffs() {
                poly_w[layout.slot_to_poly_idx(s)] = c;
                s += 1;
            }
        }
        for (j, v) in splits.iter().enumerate() {
            let base = layout.sc1_a0_split_start(j);
            for (b, &c) in v.coeffs().iter().enumerate() {
                poly_w[layout.slot_to_poly_idx(base + b)] = c;
            }
        }
        zeroize_ext(std::slice::from_mut(&mut a0_head));
        zeroize_ext(&mut splits);
    }

    /// Exact `eq(tau, x)`-weighted sum over `{0, 1}^m` for Gruen's `eq`-factored CFS17 sumcheck.
    fn eq_weighted_sum(&self, tau: &[E]) -> E {
        debug_assert_eq!(tau.len(), self.m);
        let mut acc = self.a0;
        for i in 0..self.m {
            let mut c_i = E::ZERO;
            for j in 0..self.deg {
                c_i += self.coeffs[i * self.deg + j];
            }
            acc += c_i * tau[i];
        }
        acc
    }

    fn round_evals_eq_factored(&self, round_k: usize, bound_r: &[E], tau: &[E]) -> Vec<E> {
        let mut base = self.a0;
        for i in 0..round_k {
            let mut rp = bound_r[i];
            for j in 0..self.deg {
                base += self.coeffs[i * self.deg + j] * rp;
                rp *= bound_r[i];
            }
        }
        for i in (round_k + 1)..self.m {
            let mut c_i = E::ZERO;
            for j in 0..self.deg {
                c_i += self.coeffs[i * self.deg + j];
            }
            base += c_i * tau[i];
        }
        let mut out = Vec::with_capacity(self.deg + 1);
        for t in 0..=self.deg {
            let tf = Fp::new(t as u32);
            let mut tp = tf;
            let mut var_part = E::ZERO;
            for j in 0..self.deg {
                var_part += self.coeffs[round_k * self.deg + j].scale_fp(tp);
                tp *= tf;
            }
            out.push(base + var_part);
        }
        out
    }

    fn eval_at(&self, r: &[E]) -> E {
        debug_assert_eq!(r.len(), self.m);
        let mut acc = self.a0;
        for i in 0..self.m {
            let mut rp = r[i];
            for j in 0..self.deg {
                acc += self.coeffs[i * self.deg + j] * rp;
                rp *= r[i];
            }
        }
        acc
    }
}

/// Fold `lam_sum * S_R + lam_eval * R(r)` into sparse `(poly_idx, E)` linear terms!
fn cfs_mask_linear_terms<E: ExtField>(
    layout: &ZkPolyLayout,
    start_slot: usize,
    m: usize,
    deg: usize,
    eq_tau: Option<&[E]>,
    r: &[E],
    lam_sum: E,
    lam_eval: E,
) -> Vec<(usize, E)> {
    let mut basis = Vec::with_capacity(E::DEG);
    for b in 0..E::DEG {
        let mut c = [Fp::ZERO; 7];
        c[b] = Fp::ONE;
        basis.push(E::from_coeffs(&c[..E::DEG]));
    }

    let mut out = Vec::with_capacity(E::DEG * (1 + m * deg));
    let mut push_ext = |slot_base: usize, w: E| {
        for (b, &eb) in basis.iter().enumerate() {
            out.push((layout.slot_to_poly_idx(slot_base + b), w * eb));
        }
    };

    match eq_tau {
        Some(tau) => {
            debug_assert_eq!(tau.len(), m);
            push_ext(start_slot, lam_sum + lam_eval);
            let mut slot = start_slot + E::DEG;
            for i in 0..m {
                let sum_part = lam_sum * tau[i];
                let mut rp = r[i];
                for _j in 0..deg {
                    push_ext(slot, sum_part + lam_eval * rp);
                    slot += E::DEG;
                    rp *= r[i];
                }
            }
        }
        None => {
            let pow_m = Fp::TWO.pow(m as u64);
            let pow_m1 = Fp::TWO.pow((m - 1) as u64);
            push_ext(start_slot, lam_sum.scale_fp(pow_m) + lam_eval);
            let mut slot = start_slot + E::DEG;
            let sum_part = lam_sum.scale_fp(pow_m1);
            for i in 0..m {
                let mut rp = r[i];
                for _j in 0..deg {
                    push_ext(slot, sum_part + lam_eval * rp);
                    slot += E::DEG;
                    rp *= r[i];
                }
            }
        }
    }
    out
}

/// Same as `cfs_mask_linear_terms` for `mask_sc1`, additionally assigning `w_a0` to every
/// zero-sum `a0` split copy at `layout.sc1_a0_split_start(j)`.
fn cfs_mask_linear_terms_split_a0<E: ExtField>(
    layout: &ZkPolyLayout,
    start_slot: usize,
    m: usize,
    deg: usize,
    eq_tau: Option<&[E]>,
    r: &[E],
    lam_sum: E,
    lam_eval: E,
) -> Vec<(usize, E)> {
    let mut out = cfs_mask_linear_terms(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval);
    let mut basis = Vec::with_capacity(E::DEG);
    for b in 0..E::DEG {
        let mut c = [Fp::ZERO; 7];
        c[b] = Fp::ONE;
        basis.push(E::from_coeffs(&c[..E::DEG]));
    }
    let w_a0 = match eq_tau {
        Some(_) => lam_sum + lam_eval,
        None => lam_sum.scale_fp(Fp::TWO.pow(m as u64)) + lam_eval,
    };
    out.reserve(ZkPolyLayout::SC1_A0_EXTRA_SPLITS * E::DEG);
    for j in 0..ZkPolyLayout::SC1_A0_EXTRA_SPLITS {
        let base = layout.sc1_a0_split_start(j);
        for (b, &eb) in basis.iter().enumerate() {
            out.push((layout.slot_to_poly_idx(base + b), w_a0 * eb));
        }
    }
    out
}

#[derive(Clone, Debug)]
pub struct SpartanWhirStats {
    pub num_constraints: usize,
    pub num_priv_vars: usize,
    pub num_lookups: usize,
    pub num_table_rows: usize,
    pub log_w: u32,
    pub zk_blind_slots: usize,
    pub gkr_layers: usize,
    pub total_proof_bytes: usize,
    pub sumcheck_bytes: usize,
    pub gkr_bytes: usize,
    pub whir_bytes: usize,
    pub whir_merkle_bytes: usize,
    pub whir_leaf_bytes: usize,
    pub whir_final_bytes: usize,
    pub prove_ms: f64,
    pub verify_ms: f64,
}

// ============================================================================
// Exact Multilinear Lagrange `eq(r, x)`, Fraction Gate & 18-Core Masked Sumchecks
// ============================================================================

fn build_eq_table_serial<E: ExtField>(r: &[E]) -> Vec<E> {
    let m = r.len();
    let mut eq = Vec::with_capacity(1usize << m);
    eq.push(E::ONE);
    for &ri in r {
        let one_m_r = E::ONE - ri;
        let cur_len = eq.len();
        for i in 0..cur_len {
            let v = eq[i];
            eq[i] = v * one_m_r;
            eq.push(v * ri);
        }
    }
    eq
}

fn build_eq_table<E: ExtField>(r: &[E]) -> Vec<E> {
    let m = r.len();
    if m < 12 {
        return build_eq_table_serial(r);
    }
    let split = m / 2;
    let eq_lo = build_eq_table_serial(&r[..split]);
    let eq_hi = build_eq_table_serial(&r[split..]);
    let lo_len = eq_lo.len();
    let mut out = vec![E::ZERO; 1usize << m];
    let nt = num_threads();
    let hi_per_thread = (eq_hi.len() + nt - 1) / nt;
    thread::scope(|s| {
        for (t_idx, chunk) in out.chunks_mut(hi_per_thread * lo_len).enumerate() {
            let hi_start = t_idx * hi_per_thread;
            let eq_lo_ref = &eq_lo;
            let eq_hi_ref = &eq_hi;
            s.spawn(move || {
                for (off, row) in chunk.chunks_mut(lo_len).enumerate() {
                    let h = eq_hi_ref[hi_start + off];
                    for (dst, &l) in row.iter_mut().zip(eq_lo_ref.iter()) {
                        *dst = h * l;
                    }
                }
            });
        }
    });
    out
}

/// Build all `m` suffix equality tables `out[k] = build_eq_table(&tau[k + 1..m])` in ONE bottom-up pass!
fn build_eq_suffix_tables<E: ExtField>(tau: &[E]) -> Vec<Vec<E>> {
    let m = tau.len();
    let mut out: Vec<Vec<E>> = vec![Vec::new(); m];
    if m == 0 {
        return out;
    }
    out[m - 1] = vec![E::ONE];
    let nt = num_threads();
    for k in (0..m - 1).rev() {
        let prev = &out[k + 1];
        let tk = tau[k + 1];
        let omt = E::ONE - tk;
        let n_prev = prev.len();
        let mut next = vec![E::ZERO; n_prev * 2];
        if n_prev < 4096 {
            for j in 0..n_prev {
                let v = prev[j];
                next[2 * j] = omt * v;
                next[2 * j + 1] = tk * v;
            }
        } else {
            let chunk = (n_prev + nt - 1) / nt;
            thread::scope(|s| {
                for (t, dst) in next.chunks_mut(chunk * 2).enumerate() {
                    let start = t * chunk;
                    s.spawn(move || {
                        let pairs = dst.len() / 2;
                        for off in 0..pairs {
                            let v = prev[start + off];
                            dst[2 * off] = omt * v;
                            dst[2 * off + 1] = tk * v;
                        }
                    });
                }
            });
        }
        out[k] = next;
    }
    out
}

pub fn mle_point_to_whir_pow_point<E: ExtField>(r: &[E]) -> Result<(E, Vec<E>), &'static str> {
    let mut scale = E::ONE;
    let mut u = Vec::with_capacity(r.len());
    for &ri in r {
        if ri == E::ONE {
            return Err("spartan: MLE evaluation coordinate equals 1 (singular WHIR transform)");
        }
        let omr = E::ONE - ri;
        scale *= omr;
        u.push(ri * omr.inv());
    }
    if scale == E::ZERO {
        return Err("spartan: singular zero scale in MLE->WHIR transform");
    }
    Ok((scale, u))
}

pub(crate) fn build_eq_table_pub<E: ExtField>(r: &[E]) -> Vec<E> {
    build_eq_table(r)
}

pub(crate) fn build_eq_suffix_tables_pub<E: ExtField>(tau: &[E]) -> Vec<Vec<E>> {
    build_eq_suffix_tables(tau)
}

#[inline]
pub(crate) fn eval_deg_n_pub<E: ExtField, const N: usize>(g: &[E; N], alpha: E) -> E {
    eval_deg_n(g, alpha)
}

pub(crate) fn fold_ext_vec_pub<E: ExtField>(v: &[E], r: E) -> Vec<E> {
    fold_ext_vec(v, r)
}

pub(crate) fn fold_fp_to_ext_vec_pub<E: ExtField>(v: &[Fp], r: E) -> Vec<E> {
    fold_fp_to_ext_vec(v, r)
}

/// 18-core split-table MLE evaluation `<poly_w, eq(r)>` (`O(2^{m/2})` RAM = `< 32 KB`!).
fn eval_mle_fp_at_ext<E: ExtField>(poly_w: &[Fp], r: &[E]) -> E {
    let m = r.len();
    debug_assert_eq!(poly_w.len(), 1usize << m);
    let mid = m / 2;
    let eq_lo = build_eq_table_serial(&r[..mid]);
    let eq_hi = build_eq_table_serial(&r[mid..]);
    let lo_len = eq_lo.len();
    let hi_len = eq_hi.len();
    if poly_w.len() < 4096 {
        let mut tot = E::ZERO;
        for hi in 0..hi_len {
            let row = &poly_w[hi * lo_len..(hi + 1) * lo_len];
            let mut acc = E::ZERO;
            for (lo, &fp_v) in row.iter().enumerate() {
                acc += eq_lo[lo].scale_fp(fp_v);
            }
            tot += eq_hi[hi] * acc;
        }
        return tot;
    }
    let nt = num_threads();
    let chunk = (hi_len + nt - 1) / nt;
    let eq_lo_r = &eq_lo;
    let eq_hi_r = &eq_hi;
    thread::scope(|s| {
        let handles: Vec<_> = (0..nt)
            .map(|t| {
                let lo_h = t * chunk;
                let hi_h = ((t + 1) * chunk).min(hi_len);
                s.spawn(move || {
                    let mut loc = E::ZERO;
                    for hi in lo_h..hi_h {
                        let row = &poly_w[hi * lo_len..(hi + 1) * lo_len];
                        let mut acc = E::ZERO;
                        for (lo, &fp_v) in row.iter().enumerate() {
                            acc += eq_lo_r[lo].scale_fp(fp_v);
                        }
                        loc += eq_hi_r[hi] * acc;
                    }
                    loc
                })
            })
            .collect();
        let mut tot = E::ZERO;
        for h in handles {
            tot += h.join().unwrap();
        }
        tot
    })
}

fn absorb_spartan_header_dims(
    tr: &mut Transcript,
    num_pub: usize,
    num_constraints: usize,
    num_lookups: usize,
    layout: &ZkPolyLayout,
    cfg: &WhirConfig,
) {
    let mut dims = Vec::with_capacity(6 * 4 + 3);
    dims.extend_from_slice(&(num_pub as u32).to_le_bytes());
    dims.extend_from_slice(&(layout.num_priv as u32).to_le_bytes());
    dims.extend_from_slice(&(num_constraints as u32).to_le_bytes());
    dims.extend_from_slice(&(num_lookups as u32).to_le_bytes());
    dims.extend_from_slice(&(layout.t_len as u32).to_le_bytes());
    dims.extend_from_slice(&layout.log_w.to_le_bytes());
    dims.push(layout.has_bitgkr as u8);
    if layout.has_bitgkr {
        dims.push(layout.bitgkr_log_r as u8);
        dims.push(layout.bitgkr_scb_vars as u8);
    }
    tr.absorb_bytes(0x00, &dims);
    absorb_whir_config(tr, cfg);
}

fn absorb_spartan_header(
    tr: &mut Transcript,
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    cfg: &WhirConfig,
) {
    absorb_spartan_header_dims(tr, cs.num_pub, cs.constraints.len(), cs.lookups.len(), layout, cfg);
}

#[inline]
fn eval_deg2_012<E: ExtField>(g0: E, g1: E, g2: E, alpha: E) -> E {
    let one = E::ONE;
    let two = E::from_fp(Fp::TWO);
    let inv2 = Fp::INV_TWO;
    let a1 = alpha - one;
    let a2 = alpha - two;
    g0 * (a1 * a2).scale_fp(inv2) - g1 * (alpha * a2) + g2 * (alpha * a1).scale_fp(inv2)
}

#[inline]
fn eval_deg_n<E: ExtField, const N: usize>(g: &[E; N], alpha: E) -> E {
    let mut diff = [E::ZERO; N];
    for i in 0..N {
        diff[i] = alpha - E::from_fp(Fp::new(i as u32));
    }
    let mut pref = [E::ONE; N];
    for i in 1..N {
        pref[i] = pref[i - 1] * diff[i - 1];
    }
    let mut suff = [E::ONE; N];
    for i in (0..N - 1).rev() {
        suff[i] = suff[i + 1] * diff[i + 1];
    }
    let mut fact = [Fp::ONE; N];
    for i in 1..N {
        fact[i] = fact[i - 1] * Fp::new(i as u32);
    }
    let mut acc = E::ZERO;
    for i in 0..N {
        let mut denom = fact[i] * fact[N - 1 - i];
        if ((N - 1 - i) & 1) == 1 {
            denom = -denom;
        }
        let w_i = denom.inv();
        acc += g[i] * (pref[i] * suff[i]).scale_fp(w_i);
    }
    acc
}

#[inline]
fn eval_frac_gate<E: ExtField, const K: usize>(p: &[E; K], q: &[E; K]) -> (E, E) {
    let mut pref = [E::ONE; K];
    for k in 1..K {
        pref[k] = pref[k - 1] * q[k - 1];
    }
    let prod_q = pref[K - 1] * q[K - 1];
    let mut suff = E::ONE;
    let mut sum_p = E::ZERO;
    for k in (0..K).rev() {
        sum_p += p[k] * (pref[k] * suff);
        suff *= q[k];
    }
    (sum_p, prod_q)
}

fn fold_ext_vec<E: ExtField>(v: &[E], r: E) -> Vec<E> {
    let half = v.len() / 2;
    let omr = E::ONE - r;
    if half < 8192 {
        let mut out = Vec::with_capacity(half);
        for j in 0..half {
            out.push(omr * v[2 * j] + r * v[2 * j + 1]);
        }
        return out;
    }
    let mut out = vec![E::ZERO; half];
    let nt = num_threads();
    let chunk = (half + nt - 1) / nt;
    thread::scope(|s| {
        for (t, dst) in out.chunks_mut(chunk).enumerate() {
            let start = t * chunk;
            s.spawn(move || {
                for (off, d) in dst.iter_mut().enumerate() {
                    let j = start + off;
                    *d = omr * v[2 * j] + r * v[2 * j + 1];
                }
            });
        }
    });
    out
}

fn fold_fp_to_ext_vec<E: ExtField>(v: &[Fp], r: E) -> Vec<E> {
    let half = v.len() / 2;
    let omr = E::ONE - r;
    if half < 8192 {
        let mut out = Vec::with_capacity(half);
        for j in 0..half {
            out.push(omr.scale_fp(v[2 * j]) + r.scale_fp(v[2 * j + 1]));
        }
        return out;
    }
    let mut out = vec![E::ZERO; half];
    let nt = num_threads();
    let chunk = (half + nt - 1) / nt;
    thread::scope(|s| {
        for (t, dst) in out.chunks_mut(chunk).enumerate() {
            let start = t * chunk;
            s.spawn(move || {
                for (off, d) in dst.iter_mut().enumerate() {
                    let j = start + off;
                    *d = omr.scale_fp(v[2 * j]) + r.scale_fp(v[2 * j + 1]);
                }
            });
        }
    });
    out
}

/// 18-core **Gruen `eq`-Factored** CFS17 Zero-Knowledge Degree-2 Sumcheck Prover with optional `μSKS-FS`!
fn prove_r1cs_zerocheck_zk<E: ExtField>(
    tau: &[E],
    az_fp: Vec<Fp>,
    bz_fp: Vec<Fp>,
    cz_fp: Vec<Fp>,
    mask: &CfsMask<E>,
    rho: E,
    s_mask: E,
    sc3_sks_t: u64,
    tr: &mut Transcript,
) -> (Vec<E>, Vec<E>, E, E, E, E) {
    let m = tau.len();
    debug_assert_eq!(az_fp.len(), 1usize << m);
    let eq_suf = build_eq_suffix_tables(tau);
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * SC1_DEG);
    let mut cur_sum = rho * s_mask;
    let nt = num_threads();

    let half0 = az_fp.len() / 2;
    let eq0 = &eq_suf[0];
    let (mut h0, mut h2) = if half0 < 4096 {
        let (mut h0, mut h2) = (E::ZERO, E::ZERO);
        for j in 0..half0 {
            let a0 = az_fp[2 * j]; let a1 = az_fp[2 * j + 1];
            let b0 = bz_fp[2 * j]; let b1 = bz_fp[2 * j + 1];
            let c0 = cz_fp[2 * j]; let c1 = cz_fp[2 * j + 1];
            let e = eq0[j];
            h0 += e.scale_fp(a0 * b0 - c0);
            let a2 = (a1 + a1) - a0;
            let b2 = (b1 + b1) - b0;
            let c2 = (c1 + c1) - c0;
            h2 += e.scale_fp(a2 * b2 - c2);
        }
        (h0, h2)
    } else {
        let chunk = (half0 + nt - 1) / nt;
        let az_r = &az_fp; let bz_r = &bz_fp; let cz_r = &cz_fp;
        thread::scope(|s| {
            let handles: Vec<_> = (0..nt)
                .map(|t| {
                    let lo = t * chunk;
                    let hi = ((t + 1) * chunk).min(half0);
                    s.spawn(move || {
                        let (mut h0, mut h2) = (E::ZERO, E::ZERO);
                        for j in lo..hi {
                            let a0 = az_r[2 * j]; let a1 = az_r[2 * j + 1];
                            let b0 = bz_r[2 * j]; let b1 = bz_r[2 * j + 1];
                            let c0 = cz_r[2 * j]; let c1 = cz_r[2 * j + 1];
                            let e = eq0[j];
                            h0 += e.scale_fp(a0 * b0 - c0);
                            let a2 = (a1 + a1) - a0;
                            let b2 = (b1 + b1) - b0;
                            let c2 = (c1 + c1) - c0;
                            h2 += e.scale_fp(a2 * b2 - c2);
                        }
                        (h0, h2)
                    })
                })
                .collect();
            let mut tot = (E::ZERO, E::ZERO);
            for h in handles {
                let x = h.join().unwrap();
                tot.0 += x.0; tot.1 += x.1;
            }
            tot
        })
    };
    let rm0 = mask.round_evals_eq_factored(0, &challenges, tau);
    h0 += rho * rm0[0];
    h2 += rho * rm0[2];
    let h1 = (cur_sum - (E::ONE - tau[0]) * h0) * tau[0].inv();

    flat_polys.push(h0);
    flat_polys.push(h2);
    tr.absorb_ext(0x40, h0);
    tr.absorb_ext(0x41, h2);
    if sc3_sks_t > 1 {
        tr.sks_stretch(sc3_sks_t, 1);
    }
    let r0 = tr.challenge_ext::<E>();
    challenges.push(r0);
    cur_sum = eval_deg2_012(h0, h1, h2, r0);

    let mut az = fold_fp_to_ext_vec(&az_fp, r0);
    let mut bz = fold_fp_to_ext_vec(&bz_fp, r0);
    let mut cz = fold_fp_to_ext_vec(&cz_fp, r0);

    for round_k in 1..m {
        let half = az.len() / 2;
        let eq_s = &eq_suf[round_k];
        let (mut h0, mut h2) = if half < 4096 {
            let (mut h0, mut h2) = (E::ZERO, E::ZERO);
            for j in 0..half {
                let a0 = az[2 * j]; let a1 = az[2 * j + 1];
                let b0 = bz[2 * j]; let b1 = bz[2 * j + 1];
                let c0 = cz[2 * j]; let c1 = cz[2 * j + 1];
                let e = eq_s[j];
                h0 += e * (a0 * b0 - c0);
                let a2 = (a1 + a1) - a0;
                let b2 = (b1 + b1) - b0;
                let c2 = (c1 + c1) - c0;
                h2 += e * (a2 * b2 - c2);
            }
            (h0, h2)
        } else {
            let chunk = (half + nt - 1) / nt;
            let az_r = &az; let bz_r = &bz; let cz_r = &cz;
            thread::scope(|s| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        s.spawn(move || {
                            let (mut h0, mut h2) = (E::ZERO, E::ZERO);
                            for j in lo..hi {
                                let a0 = az_r[2 * j]; let a1 = az_r[2 * j + 1];
                                let b0 = bz_r[2 * j]; let b1 = bz_r[2 * j + 1];
                                let c0 = cz_r[2 * j]; let c1 = cz_r[2 * j + 1];
                                let e = eq_s[j];
                                h0 += e * (a0 * b0 - c0);
                                let a2 = (a1 + a1) - a0;
                                let b2 = (b1 + b1) - b0;
                                let c2 = (c1 + c1) - c0;
                                h2 += e * (a2 * b2 - c2);
                            }
                            (h0, h2)
                        })
                    })
                    .collect();
                let mut tot = (E::ZERO, E::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1;
                }
                tot
            })
        };

        let rm = mask.round_evals_eq_factored(round_k, &challenges, tau);
        h0 += rho * rm[0];
        h2 += rho * rm[2];
        let tk = tau[round_k];
        let h1 = (cur_sum - (E::ONE - tk) * h0) * tk.inv();

        flat_polys.push(h0);
        flat_polys.push(h2);
        tr.absorb_ext(0x40, h0);
        tr.absorb_ext(0x41, h2);
        if sc3_sks_t > 1 {
            tr.sks_stretch(sc3_sks_t, 1);
        }
        let r = tr.challenge_ext::<E>();
        challenges.push(r);
        cur_sum = eval_deg2_012(h0, h1, h2, r);

        az = fold_ext_vec(&az, r);
        bz = fold_ext_vec(&bz, r);
        cz = fold_ext_vec(&cz, r);
    }

    let v_mask = mask.eval_at(&challenges);
    debug_assert_eq!(az[0] * bz[0] - cz[0] + rho * v_mask, cur_sum);
    (challenges, flat_polys, az[0], bz[0], cz[0], v_mask)
}

/// 18-core **Gruen `eq`-Factored** CFS17 Zero-Knowledge `K`-ary LogUp-GKR Layer Sumcheck with optional `μSKS-FS`!
fn prove_frac_gkr_layer_zk<E: ExtField, const K: usize, const DEG: usize, const N_PTS: usize>(
    tau: &[E],
    mut p: [Vec<E>; K],
    mut q: [Vec<E>; K],
    lam: E,
    raw_target: E,
    mask: &CfsMask<E>,
    rho: E,
    s_mask: E,
    sc5_sks_t: u64,
    tr: &mut Transcript,
) -> (Vec<E>, Vec<E>, [E; K], [E; K], E) {
    debug_assert_eq!(DEG, K);
    debug_assert_eq!(N_PTS, DEG + 1);
    let m = tau.len();
    let eq_suf = build_eq_suffix_tables(tau);
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * DEG);
    let mut cur_sum = raw_target + rho * s_mask;
    let nt = num_threads();

    let eval_range = |lo: usize, hi: usize, eq_s: &[E], p_r: &[Vec<E>; K], q_r: &[Vec<E>; K]| -> [E; N_PTS] {
        let mut h = [E::ZERO; N_PTS];
        for j in lo..hi {
            let e = eq_s[j];
            let mut pt = [E::ZERO; K];
            let mut dp = [E::ZERO; K];
            let mut qt = [E::ZERO; K];
            let mut dq = [E::ZERO; K];
            for k in 0..K {
                pt[k] = p_r[k][2 * j];
                dp[k] = p_r[k][2 * j + 1] - pt[k];
                qt[k] = q_r[k][2 * j];
                dq[k] = q_r[k][2 * j + 1] - qt[k];
            }
            let (gp0, gq0) = eval_frac_gate::<E, K>(&pt, &qt);
            h[0] += e * (gp0 + lam * gq0);
            for k in 0..K {
                pt[k] += dp[k] + dp[k];
                qt[k] += dq[k] + dq[k];
            }
            for t in 2..N_PTS {
                let (gp, gq) = eval_frac_gate::<E, K>(&pt, &qt);
                h[t] += e * (gp + lam * gq);
                if t + 1 < N_PTS {
                    for k in 0..K {
                        pt[k] += dp[k];
                        qt[k] += dq[k];
                    }
                }
            }
        }
        h
    };

    for round_k in 0..m {
        let eq_s = &eq_suf[round_k];
        let half = eq_s.len();
        let mut h = if half < 1024 {
            eval_range(0, half, eq_s, &p, &q)
        } else {
            let chunk = (half + nt - 1) / nt;
            let (p_r, q_r) = (&p, &q);
            thread::scope(|sc| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        sc.spawn(move || eval_range(lo, hi, eq_s, p_r, q_r))
                    })
                    .collect();
                let mut tot = [E::ZERO; N_PTS];
                for hh in handles {
                    let x = hh.join().unwrap();
                    tot[0] += x[0];
                    for idx in 2..N_PTS {
                        tot[idx] += x[idx];
                    }
                }
                tot
            })
        };
        let rm = mask.round_evals_eq_factored(round_k, &challenges, tau);
        h[0] += rho * rm[0];
        for t in 2..N_PTS {
            h[t] += rho * rm[t];
        }
        let tk = tau[round_k];
        h[1] = (cur_sum - (E::ONE - tk) * h[0]) * tk.inv();

        flat_polys.push(h[0]);
        tr.absorb_ext(0x60, h[0]);
        for t in 2..N_PTS {
            flat_polys.push(h[t]);
            tr.absorb_ext(0x61, h[t]);
        }
        if sc5_sks_t > 1 {
            tr.sks_stretch(sc5_sks_t, 1);
        }
        let r = tr.challenge_ext_nonzero::<E>();
        challenges.push(r);
        cur_sum = eval_deg_n::<E, N_PTS>(&h, r);

        for k in 0..K {
            p[k] = fold_ext_vec(&p[k], r);
            q[k] = fold_ext_vec(&q[k], r);
        }
    }

    let vp = std::array::from_fn(|k| p[k][0]);
    let vq = std::array::from_fn(|k| q[k][0]);
    let v_mask = mask.eval_at(&challenges);
    debug_assert_eq!(
        {
            let (gp, gq) = eval_frac_gate::<E, K>(&vp, &vq);
            gp + lam * gq + rho * v_mask
        },
        cur_sum
    );
    (challenges, flat_polys, vp, vq, v_mask)
}

/// Prover helper: build dense `M_priv[0..N_w]` + `pub_total` across `ZkPolyLayout` over any `E: ExtField`!
/// Each `mask_checks` entry is `(start_slot, m, deg, eq_tau, r, lam_sum, lam_eval, split_a0)`.
fn build_batched_linear_query_zk<E: ExtField>(
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    pub_inputs: &[Fp],
    r_c: &[E],
    r_bot: &[E],
    beta: E,
    gamma: E,
    lam_abc: [E; 3],
    lam_p: &[E; LOGUP_BOT_K],
    lam_q: &[E; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, Option<&[E]>, &[E], E, E, bool)],
) -> (Vec<E>, E) {
    let eq_c = build_eq_table(r_c);
    let eq_b = build_eq_table(r_bot);
    let n_bot = eq_b.len();
    let num_priv = layout.num_priv;
    let l_len = cs.lookups.len();
    let t_len = layout.t_len;
    let num_pub = cs.num_pub;
    let n_w = layout.n_w;

    let workers = if cs.constraints.len() >= 8192 { 6 } else { 1 };
    let (mut m_priv, mut pub_total) = if workers == 1 {
        let mut m_priv = vec![E::ZERO; n_w];
        let mut pub_tot = E::ZERO;
        let mut pub_extra = E::ZERO;
        let mut add_lc_weighted = |lc: &super::r1cs::LinearComb, w_coeff: E| {
            for &(var, c_fp) in &lc.terms {
                let term_w = w_coeff.scale_fp(c_fp);
                if var == 0 {
                    pub_tot += term_w;
                } else if var <= num_pub {
                    pub_tot += term_w.scale_fp(pub_inputs[var - 1]);
                } else {
                    let p_idx = layout.slot_to_poly_idx(var - (1 + num_pub));
                    m_priv[p_idx] += term_w;
                }
            }
        };
        for (i, (a, b, c)) in cs.constraints.iter().enumerate() {
            let e = eq_c[i];
            add_lc_weighted(a, lam_abc[0] * e);
            add_lc_weighted(b, lam_abc[1] * e);
            add_lc_weighted(c, lam_abc[2] * e);
        }
        for (idx, q) in cs.lookups.iter().enumerate() {
            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
            let e = eq_b[j];
            pub_extra += lam_p[k] * e;
            let lqe = lam_q[k] * e;
            pub_extra += lqe * (beta - E::from_fp(Fp::new(q.table_id)));
            let neg_lqe = -lqe;
            let mut g_pow = gamma;
            for col in &q.cols {
                add_lc_weighted(col, neg_lqe * g_pow);
                g_pow *= gamma;
            }
        }
        (m_priv, pub_tot + pub_extra)
    } else {
        let c_chunk = (cs.constraints.len() + workers - 1) / workers;
        let l_chunk = (l_len + workers - 1) / workers;
        let eq_c_r = &eq_c;
        let eq_b_r = &eq_b;
        let partials: Vec<(Vec<E>, E)> = thread::scope(|s| {
            let handles: Vec<_> = (0..workers)
                .map(|w| {
                    let c_lo = w * c_chunk;
                    let c_hi = ((w + 1) * c_chunk).min(cs.constraints.len());
                    let l_lo = w * l_chunk;
                    let l_hi = ((w + 1) * l_chunk).min(l_len);
                    s.spawn(move || {
                        let mut lm = vec![E::ZERO; n_w];
                        let mut l_pub = E::ZERO;
                        let mut l_pub_extra = E::ZERO;
                        let mut add_lc = |lc: &super::r1cs::LinearComb, w_coeff: E| {
                            for &(var, c_fp) in &lc.terms {
                                let term_w = w_coeff.scale_fp(c_fp);
                                if var == 0 {
                                    l_pub += term_w;
                                } else if var <= num_pub {
                                    l_pub += term_w.scale_fp(pub_inputs[var - 1]);
                                } else {
                                    let p_idx = layout.slot_to_poly_idx(var - (1 + num_pub));
                                    lm[p_idx] += term_w;
                                }
                            }
                        };
                        for i in c_lo..c_hi {
                            let (ref a, ref b, ref c) = cs.constraints[i];
                            let e = eq_c_r[i];
                            add_lc(a, lam_abc[0] * e);
                            add_lc(b, lam_abc[1] * e);
                            add_lc(c, lam_abc[2] * e);
                        }
                        for idx in l_lo..l_hi {
                            let q = &cs.lookups[idx];
                            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                            let e = eq_b_r[j];
                            l_pub_extra += lam_p[k] * e;
                            let lqe = lam_q[k] * e;
                            l_pub_extra += lqe * (beta - E::from_fp(Fp::new(q.table_id)));
                            let neg_lqe = -lqe;
                            let mut g_pow = gamma;
                            for col in &q.cols {
                                add_lc(col, neg_lqe * g_pow);
                                g_pow *= gamma;
                            }
                        }
                        (lm, l_pub + l_pub_extra)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut iter = partials.into_iter();
        let (mut m_priv, mut pub_tot) = iter.next().unwrap();
        let rest: Vec<_> = iter.collect();
        for (_, lp) in &rest {
            pub_tot += *lp;
        }
        let nt = num_threads();
        let m_ch = (n_w + nt - 1) / nt;
        thread::scope(|s| {
            for (t, dst) in m_priv.chunks_mut(m_ch).enumerate() {
                let start = t * m_ch;
                let rest_r = &rest;
                s.spawn(move || {
                    for (lm, _) in rest_r {
                        for (off, d) in dst.iter_mut().enumerate() {
                            *d += lm[start + off];
                        }
                    }
                });
            }
        });
        (m_priv, pub_tot)
    };

    let mut flat_t = 0usize;
    for tab in &cs.tables {
        let tid_ext = E::from_fp(Fp::new(tab.id));
        for row in &tab.rows {
            let idx = l_len + flat_t;
            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
            let e = eq_b[j];
            let mut t_val = tid_ext;
            let mut g_pow = gamma;
            for &elem in row {
                t_val += g_pow.scale_fp(elem);
                g_pow *= gamma;
            }
            pub_total += (lam_q[k] * e) * (beta - t_val);
            let p_idx = layout.slot_to_poly_idx(num_priv + flat_t);
            m_priv[p_idx] -= lam_p[k] * e;
            flat_t += 1;
        }
    }

    let total_real_slots = LOGUP_BOT_K * (n_bot - LOGUP_BLIND_BUCKETS);
    for idx in (l_len + t_len)..total_real_slots {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        pub_total += lam_q[k] * eq_b[j];
    }

    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        let e_pos = eq_b[j_pos];
        let e_neg = eq_b[j_neg];
        for k in 0..LOGUP_BOT_K {
            let pair_id = t * LOGUP_BOT_K + k;
            let slot_m = layout.logup_blind_start + 2 * pair_id;
            let slot_r = slot_m + 1;
            let idx_m = layout.slot_to_poly_idx(slot_m);
            let idx_r = layout.slot_to_poly_idx(slot_r);
            m_priv[idx_m] += lam_p[k] * e_pos;
            pub_total += (lam_q[k] * e_pos) * beta;
            m_priv[idx_r] -= lam_q[k] * e_pos;
            m_priv[idx_m] -= lam_p[k] * e_neg;
            pub_total += (lam_q[k] * e_neg) * beta;
            m_priv[idx_r] -= lam_q[k] * e_neg;
        }
    }

    for &(start_slot, m, deg, eq_tau, r, lam_sum, lam_eval, split_a0) in mask_checks {
        let terms = if split_a0 {
            cfs_mask_linear_terms_split_a0(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
        } else {
            cfs_mask_linear_terms(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
        };
        for (p_idx, coeff) in terms {
            m_priv[p_idx] += coeff;
        }
    }

    (m_priv, pub_total)
}

/// Independent Verifier helper (`ConstraintSystem`): compute public constant contribution `pub_total ∈ G`
/// BEFORE WHIR starts (zero `2^log_w` allocation!).
fn compute_batched_pub_total_zk<G: ExtField>(
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    pub_inputs: &[Fp],
    eq_c: &[G],
    eq_b: &[G],
    beta: G,
    gamma: G,
    lam_abc: [G; 3],
    lam_p: &[G; LOGUP_BOT_K],
    lam_q: &[G; LOGUP_BOT_K],
) -> G {
    let n_bot = eq_b.len();
    let num_pub = cs.num_pub;
    let l_len = cs.lookups.len();
    let t_len = layout.t_len;
    let nt = num_threads();

    let c_chunk = (cs.constraints.len() + nt - 1) / nt;
    let l_chunk = (l_len + nt - 1) / nt;
    let mut pub_total = thread::scope(|s| {
        let handles: Vec<_> = (0..nt)
            .map(|t| {
                let c_lo = t * c_chunk;
                let c_hi = ((t + 1) * c_chunk).min(cs.constraints.len());
                let l_lo = t * l_chunk;
                let l_hi = ((t + 1) * l_chunk).min(l_len);
                s.spawn(move || {
                    let mut lpub = G::ZERO;
                    let mut lpub_extra = G::ZERO;
                    let mut add_lc_pub = |lc: &super::r1cs::LinearComb, w_coeff: G| {
                        let mut p_fp = Fp::ZERO;
                        for &(var, c_fp) in &lc.terms {
                            if var == 0 {
                                p_fp += c_fp;
                            } else if var <= num_pub {
                                p_fp += c_fp * pub_inputs[var - 1];
                            }
                        }
                        if p_fp != Fp::ZERO {
                            lpub += w_coeff.scale_fp(p_fp);
                        }
                    };
                    for i in c_lo..c_hi {
                        let (ref a, ref b, ref c) = cs.constraints[i];
                        let e = eq_c[i];
                        add_lc_pub(a, lam_abc[0] * e);
                        add_lc_pub(b, lam_abc[1] * e);
                        add_lc_pub(c, lam_abc[2] * e);
                    }
                    for idx in l_lo..l_hi {
                        let q = &cs.lookups[idx];
                        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                        let e = eq_b[j];
                        lpub_extra += lam_p[k] * e;
                        let lqe = lam_q[k] * e;
                        lpub_extra += lqe * (beta - G::from_fp(Fp::new(q.table_id)));
                        let neg_lqe = -lqe;
                        let mut g_pow = gamma;
                        for col in &q.cols {
                            add_lc_pub(col, neg_lqe * g_pow);
                            g_pow *= gamma;
                        }
                    }
                    lpub + lpub_extra
                })
            })
            .collect();
        let mut tot = G::ZERO;
        for h in handles {
            tot += h.join().unwrap();
        }
        tot
    });

    let mut start_t = 0usize;
    for tab in &cs.tables {
        let tid_ext = G::from_fp(Fp::new(tab.id));
        for (local_i, row) in tab.rows.iter().enumerate() {
            let idx = l_len + start_t + local_i;
            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
            let mut t_val = tid_ext;
            let mut g_pow = gamma;
            for &elem in row {
                t_val += g_pow.scale_fp(elem);
                g_pow *= gamma;
            }
            pub_total += (lam_q[k] * eq_b[j]) * (beta - t_val);
        }
        start_t += tab.rows.len();
    }

    let total_real_slots = LOGUP_BOT_K * (n_bot - LOGUP_BLIND_BUCKETS);
    for idx in (l_len + t_len)..total_real_slots {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        pub_total += lam_q[k] * eq_b[j];
    }

    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        let e_sum = eq_b[j_pos] + eq_b[j_neg];
        for k in 0..LOGUP_BOT_K {
            pub_total += (lam_q[k] * e_sum) * beta;
        }
    }
    pub_total
}

/// Independent Verifier **ZERO-ALLOCATION 18-Core Folded Evaluator** (`ConstraintSystem`) for SC3-Fusion:
/// computes `<lift(gamma_extra * M_base), eq_lo * final_coeffs>` in `P` with ZERO `2^log_w` `eq_w` array!
#[allow(clippy::too_many_arguments)]
fn eval_batched_priv_at_folded_zk<G: ExtField, P: ExtField>(
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    eq_c: &[G],
    eq_b: &[G],
    gamma: G,
    lam_abc: [G; 3],
    lam_p: &[G; LOGUP_BOT_K],
    lam_q: &[G; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, Option<&[G]>, &[G], G, G, bool)],
    eq_lo: &[P],
    final_coeffs: &[P],
    folded_vars: usize,
    u_basis: &[P],
) -> P {
    let n_bot = eq_b.len();
    let num_pub = cs.num_pub;
    let num_priv = layout.num_priv;
    let l_len = cs.lookups.len();
    let t_len = layout.t_len;
    let lo_mask = (1usize << folded_vars) - 1;
    let nt = num_threads();

    let c_chunk = (cs.constraints.len() + nt - 1) / nt;
    let l_chunk = (l_len + nt - 1) / nt;
    let mut acc = thread::scope(|s| {
        let handles: Vec<_> = (0..nt)
            .map(|t| {
                let c_lo = t * c_chunk;
                let c_hi = ((t + 1) * c_chunk).min(cs.constraints.len());
                let l_lo = t * l_chunk;
                let l_hi = ((t + 1) * l_chunk).min(l_len);
                s.spawn(move || {
                    let mut lm = P::ZERO;
                    let w_slot = |p_idx: usize| -> P {
                        eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars]
                    };
                    let mut eval_lc_priv = |lc: &super::r1cs::LinearComb, w_coeff: G| {
                        let mut priv_acc = P::ZERO;
                        for &(var, c_fp) in &lc.terms {
                            if var > num_pub {
                                let p_idx = layout.slot_to_poly_idx(var - (1 + num_pub));
                                priv_acc += w_slot(p_idx).scale_fp(c_fp);
                            }
                        }
                        if priv_acc != P::ZERO {
                            lm += apply_lift_basis(w_coeff, u_basis) * priv_acc;
                        }
                    };
                    for i in c_lo..c_hi {
                        let (ref a, ref b, ref c) = cs.constraints[i];
                        let e = eq_c[i];
                        eval_lc_priv(a, lam_abc[0] * e);
                        eval_lc_priv(b, lam_abc[1] * e);
                        eval_lc_priv(c, lam_abc[2] * e);
                    }
                    for idx in l_lo..l_hi {
                        let q = &cs.lookups[idx];
                        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                        let neg_lqe = -(lam_q[k] * eq_b[j]);
                        let mut g_pow = gamma;
                        for col in &q.cols {
                            eval_lc_priv(col, neg_lqe * g_pow);
                            g_pow *= gamma;
                        }
                    }
                    lm
                })
            })
            .collect();
        let mut tot = P::ZERO;
        for h in handles {
            tot += h.join().unwrap();
        }
        tot
    });

    let w_slot = |p_idx: usize| -> P { eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars] };
    for flat_t in 0..t_len {
        let idx = l_len + flat_t;
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        let p_idx = layout.slot_to_poly_idx(num_priv + flat_t);
        acc -= apply_lift_basis(lam_p[k] * eq_b[j], u_basis) * w_slot(p_idx);
    }

    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        let e_pos = eq_b[j_pos];
        let e_neg = eq_b[j_neg];
        for k in 0..LOGUP_BOT_K {
            let pair_id = t * LOGUP_BOT_K + k;
            let slot_m = layout.logup_blind_start + 2 * pair_id;
            let slot_r = slot_m + 1;
            let wm = w_slot(layout.slot_to_poly_idx(slot_m));
            let wr = w_slot(layout.slot_to_poly_idx(slot_r));
            acc += apply_lift_basis(lam_p[k] * (e_pos - e_neg), u_basis) * wm;
            acc -= apply_lift_basis(lam_q[k] * (e_pos + e_neg), u_basis) * wr;
        }
    }

    for &(start_slot, m, deg, eq_tau, r, lam_sum, lam_eval, split_a0) in mask_checks {
        let terms = if split_a0 {
            cfs_mask_linear_terms_split_a0(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
        } else {
            cfs_mask_linear_terms(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
        };
        for (p_idx, coeff) in terms {
            acc += apply_lift_basis(coeff, u_basis) * w_slot(p_idx);
        }
    }

    acc
}

/// Independent Verifier helper (`VerifierKey` `vk.bin`): compute public constant contribution `pub_total ∈ G`
/// BEFORE WHIR starts (zero `2^log_w` allocation!).
fn compute_batched_pub_total_vk<G: ExtField>(
    vk: &VerifierKey,
    layout: &ZkPolyLayout,
    pub_inputs: &[Fp],
    eq_c: &[G],
    eq_b: &[G],
    beta: G,
    gamma: G,
    lam_abc: [G; 3],
    lam_p: &[G; LOGUP_BOT_K],
    lam_q: &[G; LOGUP_BOT_K],
) -> G {
    let n_bot = eq_b.len();
    let num_pub = vk.num_pub;
    let l_len = vk.num_lookups;
    let t_len = layout.t_len;
    let nt = num_threads();

    let c_chunk = (vk.num_constraints + nt - 1) / nt;
    let l_chunk = (l_len + nt - 1) / nt;
    let mut pub_total = thread::scope(|s| {
        let palette = vk.palette();
        let r1cs_lc_ptr = vk.r1cs_lc_ptr();
        let r1cs_var = vk.r1cs_var();
        let r1cs_cidx = vk.r1cs_cidx();
        let lookup_tid = vk.lookup_table_id();
        let lookup_col_ptr = vk.lookup_col_ptr();
        let col_term_ptr = vk.col_term_ptr();
        let lookup_var = vk.lookup_var();
        let lookup_cidx = vk.lookup_cidx();
        let handles: Vec<_> = (0..nt)
            .map(|t| {
                let c_lo = t * c_chunk;
                let c_hi = ((t + 1) * c_chunk).min(vk.num_constraints);
                let l_lo = t * l_chunk;
                let l_hi = ((t + 1) * l_chunk).min(l_len);
                s.spawn(move || {
                    let mut lpub = G::ZERO;
                    let mut lpub_extra = G::ZERO;
                    let mut add_csr_pub = |vars: &[u32], cidxs: &[u16], w_coeff: G| {
                        let mut p_fp = Fp::ZERO;
                        for (&var_u32, &ci) in vars.iter().zip(cidxs.iter()) {
                            let var = var_u32 as usize;
                            if var == 0 {
                                p_fp += VerifierKey::fp_at(palette[ci as usize]);
                            } else if var <= num_pub {
                                p_fp += VerifierKey::fp_at(palette[ci as usize]) * pub_inputs[var - 1];
                            }
                        }
                        if p_fp != Fp::ZERO {
                            lpub += w_coeff.scale_fp(p_fp);
                        }
                    };
                    for i in c_lo..c_hi {
                        let e = eq_c[i];
                        for k in 0..3usize {
                            let p0 = r1cs_lc_ptr[3 * i + k] as usize;
                            let p1 = r1cs_lc_ptr[3 * i + k + 1] as usize;
                            add_csr_pub(&r1cs_var[p0..p1], &r1cs_cidx[p0..p1], lam_abc[k] * e);
                        }
                    }
                    for idx in l_lo..l_hi {
                        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                        let e = eq_b[j];
                        lpub_extra += lam_p[k] * e;
                        let lqe = lam_q[k] * e;
                        let tid = lookup_tid[idx] as u32;
                        lpub_extra += lqe * (beta - G::from_fp(Fp::new(tid)));
                        let neg_lqe = -lqe;
                        let mut g_pow = gamma;
                        let col_lo = lookup_col_ptr[idx] as usize;
                        let col_hi = lookup_col_ptr[idx + 1] as usize;
                        for col_i in col_lo..col_hi {
                            let t0 = col_term_ptr[col_i] as usize;
                            let t1 = col_term_ptr[col_i + 1] as usize;
                            add_csr_pub(&lookup_var[t0..t1], &lookup_cidx[t0..t1], neg_lqe * g_pow);
                            g_pow *= gamma;
                        }
                    }
                    lpub + lpub_extra
                })
            })
            .collect();
        let mut tot = G::ZERO;
        for h in handles {
            tot += h.join().unwrap();
        }
        tot
    });

    let mut start_t = 0usize;
    let table_ids = vk.table_id();
    let table_arities = vk.table_arity();
    let table_rcounts = vk.table_row_count();
    let table_vals_all = vk.table_vals();
    for ti in 0..vk.num_tables {
        let tid_ext = G::from_fp(Fp::new(table_ids[ti]));
        let arity = table_arities[ti] as usize;
        let nrows = table_rcounts[ti] as usize;
        let val_off = vk.table_val_offset[ti];
        let t_slice = &table_vals_all[val_off..val_off + nrows * arity];
        for local_i in 0..nrows {
            let idx = l_len + start_t + local_i;
            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
            let mut t_val = tid_ext;
            let mut g_pow = gamma;
            let row = &t_slice[local_i * arity..(local_i + 1) * arity];
            for &elem_u32 in row {
                t_val += g_pow.scale_fp(VerifierKey::fp_at(elem_u32));
                g_pow *= gamma;
            }
            pub_total += (lam_q[k] * eq_b[j]) * (beta - t_val);
        }
        start_t += nrows;
    }

    let total_real_slots = LOGUP_BOT_K * (n_bot - LOGUP_BLIND_BUCKETS);
    for idx in (l_len + t_len)..total_real_slots {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        pub_total += lam_q[k] * eq_b[j];
    }

    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        let e_sum = eq_b[j_pos] + eq_b[j_neg];
        for k in 0..LOGUP_BOT_K {
            pub_total += (lam_q[k] * e_sum) * beta;
        }
    }
    pub_total
}

/// Independent Verifier **ZERO-ALLOCATION 18-Core Flat-CSR Folded Evaluator** (`VerifierKey` `vk.bin`) for SC3-Fusion!
#[allow(clippy::too_many_arguments)]
fn eval_batched_priv_at_folded_vk<G: ExtField, P: ExtField>(
    vk: &VerifierKey,
    layout: &ZkPolyLayout,
    eq_c: &[G],
    eq_b: &[G],
    gamma: G,
    lam_abc: [G; 3],
    lam_p: &[G; LOGUP_BOT_K],
    lam_q: &[G; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, Option<&[G]>, &[G], G, G, bool)],
    eq_lo: &[P],
    final_coeffs: &[P],
    folded_vars: usize,
    u_basis: &[P],
) -> P {
    let n_bot = eq_b.len();
    let num_pub = vk.num_pub;
    let num_priv = layout.num_priv;
    let l_len = vk.num_lookups;
    let t_len = layout.t_len;
    let lo_mask = (1usize << folded_vars) - 1;
    let nt = num_threads();

    let c_chunk = (vk.num_constraints + nt - 1) / nt;
    let l_chunk = (l_len + nt - 1) / nt;
    let mut acc = thread::scope(|s| {
        let palette = vk.palette();
        let r1cs_lc_ptr = vk.r1cs_lc_ptr();
        let r1cs_var = vk.r1cs_var();
        let r1cs_cidx = vk.r1cs_cidx();
        let lookup_col_ptr = vk.lookup_col_ptr();
        let col_term_ptr = vk.col_term_ptr();
        let lookup_var = vk.lookup_var();
        let lookup_cidx = vk.lookup_cidx();
        let handles: Vec<_> = (0..nt)
            .map(|t| {
                let c_lo = t * c_chunk;
                let c_hi = ((t + 1) * c_chunk).min(vk.num_constraints);
                let l_lo = t * l_chunk;
                let l_hi = ((t + 1) * l_chunk).min(l_len);
                s.spawn(move || {
                    let mut lm = P::ZERO;
                    let w_slot = |p_idx: usize| -> P {
                        eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars]
                    };
                    let mut eval_csr_priv = |vars: &[u32], cidxs: &[u16], w_coeff: G| {
                        let mut priv_acc = P::ZERO;
                        for (&var_u32, &ci) in vars.iter().zip(cidxs.iter()) {
                            let var = var_u32 as usize;
                            if var > num_pub {
                                let p_idx = layout.slot_to_poly_idx(var - (1 + num_pub));
                                priv_acc += w_slot(p_idx).scale_fp(VerifierKey::fp_at(palette[ci as usize]));
                            }
                        }
                        if priv_acc != P::ZERO {
                            lm += apply_lift_basis(w_coeff, u_basis) * priv_acc;
                        }
                    };
                    for i in c_lo..c_hi {
                        let e = eq_c[i];
                        for k in 0..3usize {
                            let p0 = r1cs_lc_ptr[3 * i + k] as usize;
                            let p1 = r1cs_lc_ptr[3 * i + k + 1] as usize;
                            eval_csr_priv(&r1cs_var[p0..p1], &r1cs_cidx[p0..p1], lam_abc[k] * e);
                        }
                    }
                    for idx in l_lo..l_hi {
                        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                        let neg_lqe = -(lam_q[k] * eq_b[j]);
                        let mut g_pow = gamma;
                        let col_lo = lookup_col_ptr[idx] as usize;
                        let col_hi = lookup_col_ptr[idx + 1] as usize;
                        for col_i in col_lo..col_hi {
                            let t0 = col_term_ptr[col_i] as usize;
                            let t1 = col_term_ptr[col_i + 1] as usize;
                            eval_csr_priv(&lookup_var[t0..t1], &lookup_cidx[t0..t1], neg_lqe * g_pow);
                            g_pow *= gamma;
                        }
                    }
                    lm
                })
            })
            .collect();
        let mut tot = P::ZERO;
        for h in handles {
            tot += h.join().unwrap();
        }
        tot
    });

    let w_slot = |p_idx: usize| -> P { eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars] };
    for flat_t in 0..t_len {
        let idx = l_len + flat_t;
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        let p_idx = layout.slot_to_poly_idx(num_priv + flat_t);
        acc -= apply_lift_basis(lam_p[k] * eq_b[j], u_basis) * w_slot(p_idx);
    }

    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        let e_pos = eq_b[j_pos];
        let e_neg = eq_b[j_neg];
        for k in 0..LOGUP_BOT_K {
            let pair_id = t * LOGUP_BOT_K + k;
            let slot_m = layout.logup_blind_start + 2 * pair_id;
            let slot_r = slot_m + 1;
            let wm = w_slot(layout.slot_to_poly_idx(slot_m));
            let wr = w_slot(layout.slot_to_poly_idx(slot_r));
            acc += apply_lift_basis(lam_p[k] * (e_pos - e_neg), u_basis) * wm;
            acc -= apply_lift_basis(lam_q[k] * (e_pos + e_neg), u_basis) * wr;
        }
    }

    for &(start_slot, m, deg, eq_tau, r, lam_sum, lam_eval, split_a0) in mask_checks {
        let terms = if split_a0 {
            cfs_mask_linear_terms_split_a0(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
        } else {
            cfs_mask_linear_terms(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
        };
        for (p_idx, coeff) in terms {
            acc += apply_lift_basis(coeff, u_basis) * w_slot(p_idx);
        }
    }

    acc
}

#[derive(Clone, Copy)]
enum VerifyCircuitRef<'a> {
    Cs(&'a ConstraintSystem),
    Vk(&'a VerifierKey),
}

/// Exact `log_w` required for a compact CSR `VerifierKey` at `deg_gkr` (`5` or `6`).
pub fn zk_required_log_w_for_vk(vk: &VerifierKey, deg_gkr: usize) -> u32 {
    ZkPolyLayout::compute_for_vk(vk, deg_gkr).log_w
}

/// Choose optimal Lean-sound **Single-Polynomial WHIR** schedule for `log_w`!
pub fn auto_whir_single_config(
    label: &'static str,
    log_w: u32,
    regime: Regime,
    model: SecurityModel,
    target_bits: u32,
    digest_bytes: usize,
    hw_sha256_mhps: f64,
    max_prover_ms: f64,
    fast_pow_cap: Option<u32>,
) -> (WhirConfig, WhirCandidate) {
    let eff_vars = log_w.max(10);
    let (cand, _) = optimize_whir_exact_wire(
        eff_vars,
        regime,
        model,
        target_bits,
        digest_bytes,
        hw_sha256_mhps,
        max_prover_ms,
    );
    let cfg = cand.to_whir_config(label, fast_pow_cap);
    (cfg, cand)
}

/// Generic Mixed-Field **Zero-Knowledge** Spartan-WHIR + 5-ary/4-ary LogUp-GKR + 3-Bit SHA Bit-GKR
/// + SC3-Fusion Single-Poly WHIR Prover (`G = E_gkr`, `P = E_pcs`)!
pub fn spartan_whir_prove_mixed<G: ExtField, P: ExtField>(
    cs: &ConstraintSystem,
    journal: &[u8],
    cfg: &WhirConfig,
) -> (Vec<u8>, SpartanWhirStats) {
    let t0 = Instant::now();
    assert_eq!(cfg.ext_gkr_deg() as usize, G::DEG);
    assert_eq!(cfg.ext_pcs_deg() as usize, P::DEG);
    let mults = cs.check_and_build_multiplicities().expect("witness must satisfy R1CS+LogUp+BitGKR");
    let layout = ZkPolyLayout::compute_for_deg(cs, G::DEG);
    assert_eq!(cfg.num_vars, layout.log_w, "cfg.num_vars must match ZkPolyLayout.log_w!");
    let n_w = layout.n_w;
    let n_c = 1usize << layout.log_c;
    let l_len = cs.lookups.len();
    let t_len = layout.t_len;
    let n_bot = logup_gkr_n_bot(l_len, t_len);
    let m_bot = n_bot.trailing_zeros() as usize;
    let m_top = logup_gkr_m_top(m_bot);
    let n_top = 1usize << m_top;
    let nt = num_threads();

    let (logup_t, sc9_t, sc5_t, sc3_t, sc2_gkr_t) = match &cfg.sks {
        Some(s) => (s.logup_t, s.sc9_t, s.sc5_t, s.sc3_t, s.sc2_gkr_t),
        None => (0, 0, 0, 0, 0),
    };

    // 0. Seed OS CSPRNG, re-randomize Bit-GKR blinding rows in `z_work`, and fill ALL `poly_w` slots!
    let mut rng = ZkRng::from_os_entropy();
    let mut z_work = cs.z.clone();
    if layout.has_bitgkr {
        cs.sha_bitgkr.refresh_blind_rows_in_z(&mut z_work, cs.num_pub, &mut rng);
    }
    let pub_inputs = &z_work[1..1 + cs.num_pub];
    let priv_vars = &z_work[1 + cs.num_pub..];

    let mut poly_w = vec![Fp::ZERO; n_w];
    {
        let chunk = (n_w + nt - 1) / nt;
        let mut child_rngs: Vec<ZkRng> = (0..nt).map(|t| rng.split_child(t as u64)).collect();
        thread::scope(|sc| {
            for (dst, mut crng) in poly_w.chunks_mut(chunk).zip(child_rngs.drain(..)) {
                sc.spawn(move || {
                    for slot in dst.iter_mut() {
                        *slot = crng.next_fp();
                    }
                });
            }
        });
    }

    for (i, &v) in priv_vars.iter().enumerate() {
        poly_w[layout.slot_to_poly_idx(i)] = v;
    }
    for (i, &m) in mults.iter().enumerate() {
        poly_w[layout.slot_to_poly_idx(layout.num_priv + i)] = m;
    }

    let mut logup_blind_mr = [(Fp::ZERO, Fp::ZERO); LOGUP_BLIND_PAIRS];
    for i in 0..LOGUP_BLIND_PAIRS {
        let m_val = rng.next_fp();
        let r_val = rng.next_fp();
        logup_blind_mr[i] = (m_val, r_val);
        let slot_m = layout.logup_blind_start + 2 * i;
        poly_w[layout.slot_to_poly_idx(slot_m)] = m_val;
        poly_w[layout.slot_to_poly_idx(slot_m + 1)] = r_val;
    }

    let (mask_sca_opt, mask_scb_opt) = if layout.has_bitgkr {
        for i in 0..BITGKR_D_BLIND_LEN {
            let b3 = Fp::new(rng.next_fp().0 & 7);
            poly_w[layout.slot_to_poly_idx(layout.bitgkr_d_blind_start + i)] = b3;
        }
        let ma = ScaCfsMask::<G>::sample(layout.bitgkr_log_r, &mut rng);
        ma.write_to_poly(&mut poly_w, &layout, layout.sca_mask_start);
        let mb = ScbCfsMask::<G>::sample(layout.bitgkr_scb_vars, &mut rng);
        mb.write_to_poly(&mut poly_w, &layout, layout.scb_mask_start);
        (Some(ma), Some(mb))
    } else {
        (None, None)
    };

    let mut mask_gkr: Vec<CfsMask<G>> = Vec::with_capacity(layout.gkr_mask_starts.len());
    for &(start_slot, m_l, deg_l) in &layout.gkr_mask_starts {
        let mk = CfsMask::<G>::sample(m_l, deg_l, &mut rng);
        mk.write_to_poly(&mut poly_w, &layout, start_slot);
        mask_gkr.push(mk);
    }

    let mask_sc1 = CfsMask::<G>::sample(layout.log_c, SC1_DEG, &mut rng);
    mask_sc1.write_to_poly_split_a0(&mut poly_w, &layout, layout.sc1_mask_start, &mut rng);

    // 1. Commit to ZK-blinded `poly_w` via Streaming Single-Poly WHIR Merkle Tree!
    let (tree_w, root_w) = whir_commit(cfg, &poly_w);

    let dom_sep: &[u8] = if cfg.sks.is_some() {
        b"bip32-pq-zkp:zk-spartan-whir-bitgkr-sks:v7"
    } else {
        b"bip32-pq-zkp:zk-spartan-whir-bitgkr:v7"
    };
    let mut tr = Transcript::new(dom_sep);
    absorb_spartan_header(&mut tr, cs, &layout, cfg);
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    // 2. Stretch by `logup_t` (`SKS-FS`), squeeze LogUp challenges `(beta, gamma)`!
    if logup_t > 1 {
        tr.sks_stretch(logup_t, 1);
    }
    let beta = tr.challenge_ext::<G>();
    let gamma = tr.challenge_ext::<G>();

    let mut raw_d = vec![G::ONE; l_len + t_len];
    if l_len >= 4096 {
        let l_chunk = (l_len + nt - 1) / nt;
        let z_ref = &z_work;
        let lookups_ref = &cs.lookups;
        thread::scope(|sc| {
            for (t, dc) in raw_d[..l_len].chunks_mut(l_chunk).enumerate() {
                let start = t * l_chunk;
                sc.spawn(move || {
                    for off in 0..dc.len() {
                        let q = &lookups_ref[start + off];
                        let mut f_val = G::from_fp(Fp::new(q.table_id));
                        let mut g_pow = gamma;
                        for col in &q.cols {
                            f_val += g_pow.scale_fp(col.eval(z_ref));
                            g_pow *= gamma;
                        }
                        dc[off] = beta - f_val;
                    }
                });
            }
        });
    } else {
        for (idx, q) in cs.lookups.iter().enumerate() {
            let mut f_val = G::from_fp(Fp::new(q.table_id));
            let mut g_pow = gamma;
            for col in &q.cols {
                f_val += g_pow.scale_fp(col.eval(&z_work));
                g_pow *= gamma;
            }
            raw_d[idx] = beta - f_val;
        }
    }

    let mut flat_t = 0usize;
    for tab in &cs.tables {
        let tid = G::from_fp(Fp::new(tab.id));
        let rows = &tab.rows;
        if rows.len() >= 2048 {
            let chunk = (rows.len() + nt - 1) / nt;
            let d_sl = &mut raw_d[l_len + flat_t..l_len + flat_t + rows.len()];
            thread::scope(|sc| {
                for (t, dc) in d_sl.chunks_mut(chunk).enumerate() {
                    let start = t * chunk;
                    sc.spawn(move || {
                        for off in 0..dc.len() {
                            let row = &rows[start + off];
                            let mut t_val = tid;
                            let mut g_pow = gamma;
                            for &elem in row {
                                t_val += g_pow.scale_fp(elem);
                                g_pow *= gamma;
                            }
                            dc[off] = beta - t_val;
                        }
                    });
                }
            });
        } else {
            for (local_i, row) in rows.iter().enumerate() {
                let mut t_val = tid;
                let mut g_pow = gamma;
                for &elem in row {
                    t_val += g_pow.scale_fp(elem);
                    g_pow *= gamma;
                }
                raw_d[l_len + flat_t + local_i] = beta - t_val;
            }
        }
        flat_t += rows.len();
    }

    let mut bot_p: [Vec<G>; LOGUP_BOT_K] = std::array::from_fn(|_| vec![G::ZERO; n_bot]);
    let mut bot_q: [Vec<G>; LOGUP_BOT_K] = std::array::from_fn(|_| vec![G::ONE; n_bot]);
    for idx in 0..l_len {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        bot_p[k][j] = G::ONE;
        bot_q[k][j] = raw_d[idx];
    }
    for t_i in 0..t_len {
        let idx = l_len + t_i;
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        bot_p[k][j] = -G::from_fp(mults[t_i]);
        bot_q[k][j] = raw_d[idx];
    }
    drop(raw_d);

    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        for k in 0..LOGUP_BOT_K {
            let (m_fp, r_fp) = logup_blind_mr[t * LOGUP_BOT_K + k];
            let m_val = G::from_fp(m_fp);
            let q_val = beta - G::from_fp(r_fp);
            bot_p[k][j_pos] = m_val;
            bot_q[k][j_pos] = q_val;
            bot_p[k][j_neg] = -m_val;
            bot_q[k][j_neg] = q_val;
        }
    }

    let mut gkr_layers: Vec<(Vec<G>, Vec<G>)> = Vec::new();
    {
        let mut p0 = vec![G::ZERO; n_bot];
        let mut q0 = vec![G::ONE; n_bot];
        if n_bot >= 4096 {
            let chunk = (n_bot + nt - 1) / nt;
            let (bp, bq) = (&bot_p, &bot_q);
            thread::scope(|sc| {
                for (t, (pc, qc)) in p0.chunks_mut(chunk).zip(q0.chunks_mut(chunk)).enumerate() {
                    let start = t * chunk;
                    sc.spawn(move || {
                        for off in 0..pc.len() {
                            let j = start + off;
                            let ps = std::array::from_fn(|k| bp[k][j]);
                            let qs = std::array::from_fn(|k| bq[k][j]);
                            let (gp, gq) = eval_frac_gate::<G, LOGUP_BOT_K>(&ps, &qs);
                            pc[off] = gp;
                            qc[off] = gq;
                        }
                    });
                }
            });
        } else {
            for j in 0..n_bot {
                let ps = std::array::from_fn(|k| bot_p[k][j]);
                let qs = std::array::from_fn(|k| bot_q[k][j]);
                let (gp, gq) = eval_frac_gate::<G, LOGUP_BOT_K>(&ps, &qs);
                p0[j] = gp;
                q0[j] = gq;
            }
        }
        gkr_layers.push((p0, q0));
    }
    while gkr_layers.last().unwrap().0.len() > n_top {
        let (prev_p, prev_q) = gkr_layers.last().unwrap();
        let next_len = prev_p.len() / LOGUP_UP_K;
        let mut np = vec![G::ZERO; next_len];
        let mut nq = vec![G::ONE; next_len];
        if next_len >= 4096 {
            let chunk = (next_len + nt - 1) / nt;
            thread::scope(|sc| {
                for (t, (pc, qc)) in np.chunks_mut(chunk).zip(nq.chunks_mut(chunk)).enumerate() {
                    let start = t * chunk;
                    sc.spawn(move || {
                        for off in 0..pc.len() {
                            let j = start + off;
                            let ps = [prev_p[4 * j], prev_p[4 * j + 1], prev_p[4 * j + 2], prev_p[4 * j + 3]];
                            let qs = [prev_q[4 * j], prev_q[4 * j + 1], prev_q[4 * j + 2], prev_q[4 * j + 3]];
                            let (gp, gq) = eval_frac_gate::<G, LOGUP_UP_K>(&ps, &qs);
                            pc[off] = gp;
                            qc[off] = gq;
                        }
                    });
                }
            });
        } else {
            for j in 0..next_len {
                let ps = [prev_p[4 * j], prev_p[4 * j + 1], prev_p[4 * j + 2], prev_p[4 * j + 3]];
                let qs = [prev_q[4 * j], prev_q[4 * j + 1], prev_q[4 * j + 2], prev_q[4 * j + 3]];
                let (gp, gq) = eval_frac_gate::<G, LOGUP_UP_K>(&ps, &qs);
                np[j] = gp;
                nq[j] = gq;
            }
        }
        gkr_layers.push((np, nq));
    }

    // 3. Zero-Knowledge Gruen `eq`-Factored Masked Sumcheck 1 (R1CS Zero-Check)!
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let tau_c: Vec<G> = (0..layout.log_c).map(|_| tr.challenge_ext_nonzero::<G>()).collect();
    let s_r1 = mask_sc1.eq_weighted_sum(&tau_c);
    tr.absorb_ext(0x48, s_r1);
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let rho_1 = tr.challenge_ext::<G>();

    let mut az_fp = vec![Fp::ZERO; n_c];
    let mut bz_fp = vec![Fp::ZERO; n_c];
    let mut cz_fp = vec![Fp::ZERO; n_c];
    let c_len = cs.constraints.len();
    if c_len >= 4096 {
        let c_chunk = (c_len + nt - 1) / nt;
        let z_ref = &z_work;
        let cons_ref = &cs.constraints;
        thread::scope(|sc| {
            for (t, ((ac, bc), cc)) in az_fp[..c_len]
                .chunks_mut(c_chunk)
                .zip(bz_fp[..c_len].chunks_mut(c_chunk))
                .zip(cz_fp[..c_len].chunks_mut(c_chunk))
                .enumerate()
            {
                let start = t * c_chunk;
                sc.spawn(move || {
                    for off in 0..ac.len() {
                        let (ref a, ref b, ref c) = cons_ref[start + off];
                        ac[off] = a.eval(z_ref);
                        bc[off] = b.eval(z_ref);
                        cc[off] = c.eval(z_ref);
                    }
                });
            }
        });
    } else {
        for (i, (a, b, c)) in cs.constraints.iter().enumerate() {
            az_fp[i] = a.eval(&z_work);
            bz_fp[i] = b.eval(&z_work);
            cz_fp[i] = c.eval(&z_work);
        }
    }
    let (r_c, sc1_polys, v_a, v_b, v_c, v_r1) =
        prove_r1cs_zerocheck_zk(&tau_c, az_fp, bz_fp, cz_fp, &mask_sc1, rho_1, s_r1, sc3_t, &mut tr);
    tr.absorb_ext(0x50, v_a);
    tr.absorb_ext(0x51, v_b);
    tr.absorb_ext(0x52, v_c);
    tr.absorb_ext(0x53, v_r1);

    // 4. Zero-Knowledge Gruen `eq`-Factored Masked 4-ary + 5-ary LogUp-GKR Proof!
    let mut gkr_flat: Vec<G> = Vec::with_capacity(520);
    let (top_p, top_q) = gkr_layers.last().unwrap();
    debug_assert_eq!(top_p.len(), n_top);
    #[cfg(debug_assertions)]
    {
        let mut frac_sum = G::ZERO;
        for i in 0..n_top {
            assert_ne!(top_q[i], G::ZERO, "LogUp-GKR top denominator is zero!");
            frac_sum += top_p[i] * top_q[i].inv();
        }
        assert_eq!(frac_sum, G::ZERO, "LogUp-GKR top fractional sum != 0!");
    }
    gkr_flat.extend_from_slice(top_p);
    gkr_flat.extend_from_slice(top_q);
    for &v in top_p {
        tr.absorb_ext(0x58, v);
    }
    for &v in top_q {
        tr.absorb_ext(0x59, v);
    }

    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let mut r_cur: Vec<G> = (0..m_top).map(|_| tr.challenge_ext_nonzero::<G>()).collect();
    let eq_top = build_eq_table(&r_cur);
    let mut claim_p = G::ZERO;
    let mut claim_q = G::ZERO;
    for i in 0..n_top {
        claim_p += top_p[i] * eq_top[i];
        claim_q += top_q[i] * eq_top[i];
    }

    let mut gkr_mask_records: Vec<(Vec<G>, Vec<G>, G, G)> = Vec::with_capacity(mask_gkr.len());
    let num_up_layers = gkr_layers.len() - 1;
    let mut gkr_mask_idx = 0usize;
    for layer_idx in (1..gkr_layers.len()).rev() {
        let (child_p, child_q) = &gkr_layers[layer_idx - 1];
        let out_len = child_p.len() / LOGUP_UP_K;
        let mut cp: [Vec<G>; LOGUP_UP_K] = std::array::from_fn(|_| vec![G::ZERO; out_len]);
        let mut cq: [Vec<G>; LOGUP_UP_K] = std::array::from_fn(|_| vec![G::ZERO; out_len]);
        for j in 0..out_len {
            for k in 0..LOGUP_UP_K {
                cp[k][j] = child_p[4 * j + k];
                cq[k][j] = child_q[4 * j + k];
            }
        }
        if sc2_gkr_t > 1 {
            tr.sks_stretch(sc2_gkr_t, 1);
        }
        let lam = tr.challenge_ext::<G>();
        let mk = &mask_gkr[gkr_mask_idx];
        let s_mk = mk.eq_weighted_sum(&r_cur);
        gkr_flat.push(s_mk);
        tr.absorb_ext(0x5A, s_mk);
        if sc2_gkr_t > 1 {
            tr.sks_stretch(sc2_gkr_t, 1);
        }
        let rho_mk = tr.challenge_ext::<G>();

        let (r_next, sc_polys, vp, vq, v_mk) =
            prove_frac_gkr_layer_zk::<G, LOGUP_UP_K, LOGUP_UP_DEG, { LOGUP_UP_DEG + 1 }>(
                &r_cur, cp, cq, lam, claim_p + lam * claim_q, mk, rho_mk, s_mk, sc5_t, &mut tr,
            );
        gkr_flat.extend_from_slice(&sc_polys);
        gkr_flat.extend_from_slice(&vp);
        gkr_flat.extend_from_slice(&vq);
        gkr_flat.push(v_mk);
        for k in 0..LOGUP_UP_K {
            tr.absorb_ext(0x62, vp[k]);
            tr.absorb_ext(0x63, vq[k]);
        }
        tr.absorb_ext(0x66, v_mk);
        gkr_mask_records.push((r_cur.clone(), r_next.clone(), s_mk, v_mk));
        gkr_mask_idx += 1;

        if sc2_gkr_t > 1 {
            tr.sks_stretch(sc2_gkr_t, 1);
        }
        let u0 = tr.challenge_ext_nonzero::<G>();
        let u1 = tr.challenge_ext_nonzero::<G>();
        let o0 = G::ONE - u0;
        let o1 = G::ONE - u1;
        let w = [o0 * o1, u0 * o1, o0 * u1, u0 * u1];
        claim_p = w[0] * vp[0] + w[1] * vp[1] + w[2] * vp[2] + w[3] * vp[3];
        claim_q = w[0] * vq[0] + w[1] * vq[1] + w[2] * vq[2] + w[3] * vq[3];
        let mut next_r = Vec::with_capacity(r_next.len() + 2);
        next_r.push(u0);
        next_r.push(u1);
        next_r.extend_from_slice(&r_next);
        r_cur = next_r;
    }
    drop(gkr_layers);

    // Bottom 5-ary GKR layer
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let lam_bot = tr.challenge_ext::<G>();
    let mk_bot = &mask_gkr[gkr_mask_idx];
    let s_mk_bot = mk_bot.eq_weighted_sum(&r_cur);
    gkr_flat.push(s_mk_bot);
    tr.absorb_ext(0x5A, s_mk_bot);
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let rho_bot = tr.challenge_ext::<G>();

    let (r_bot, bot_sc_polys, vp_bot, vq_bot, v_mk_bot) =
        prove_frac_gkr_layer_zk::<G, LOGUP_BOT_K, LOGUP_BOT_DEG, { LOGUP_BOT_DEG + 1 }>(
            &r_cur, bot_p, bot_q, lam_bot, claim_p + lam_bot * claim_q, mk_bot, rho_bot, s_mk_bot, sc5_t, &mut tr,
        );
    gkr_flat.extend_from_slice(&bot_sc_polys);
    gkr_flat.extend_from_slice(&vp_bot);
    gkr_flat.extend_from_slice(&vq_bot);
    gkr_flat.push(v_mk_bot);
    for k in 0..LOGUP_BOT_K {
        tr.absorb_ext(0x64, vp_bot[k]);
        tr.absorb_ext(0x65, vq_bot[k]);
    }
    tr.absorb_ext(0x66, v_mk_bot);
    gkr_mask_records.push((r_cur.clone(), r_bot.clone(), s_mk_bot, v_mk_bot));

    // 4b. 3-Bit SHA-512 / SHA-256 Virtual Bit-GKR Proof (Sumcheck A + Sumcheck B)!
    let bitgkr_out_opt = if layout.has_bitgkr {
        Some(prove_sha_bitgkr(
            &cs.sha_bitgkr,
            &layout,
            &poly_w,
            mask_sca_opt.as_ref().unwrap(),
            mask_scb_opt.as_ref().unwrap(),
            sc9_t,
            sc5_t,
            sc2_gkr_t,
            &mut tr,
        ))
    } else {
        None
    };

    // 5. SC3-Fusion: Batch ALL linear claims directly into WHIR Round 0 (ZERO SC3 sumcheck!)
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let lam_abc = [tr.challenge_ext::<G>(), tr.challenge_ext::<G>(), tr.challenge_ext::<G>()];
    let lam_p: [G; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_ext::<G>());
    let lam_q: [G; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_ext::<G>());

    let lam_sc1_s = tr.challenge_ext::<G>();
    let lam_sc1_e = tr.challenge_ext::<G>();
    let mut gkr_lams = Vec::with_capacity(gkr_mask_records.len());
    for _ in 0..gkr_mask_records.len() {
        gkr_lams.push((tr.challenge_ext::<G>(), tr.challenge_ext::<G>()));
    }
    let bg_lams = if layout.has_bitgkr {
        Some((
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
        ))
    } else {
        None
    };

    // Sample ONE random HVZK evaluation point `r_zk` (`1` `G`-element `v_zk` on wire!)
    let r_zk: Vec<G> = (0..layout.log_w).map(|_| tr.challenge_ext_not_one::<G>()).collect();
    let v_zk = eval_mle_fp_at_ext(&poly_w, &r_zk);
    tr.absorb_ext(0x56, v_zk);

    let mut mask_checks: Vec<(usize, usize, usize, Option<&[G]>, &[G], G, G, bool)> =
        Vec::with_capacity(1 + gkr_mask_records.len());
    mask_checks.push((
        layout.sc1_mask_start, layout.log_c, SC1_DEG, Some(&tau_c), &r_c, lam_sc1_s, lam_sc1_e, true,
    ));
    for (idx, &(start_slot, m_l, deg_l)) in layout.gkr_mask_starts.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        mask_checks.push((
            start_slot, m_l, deg_l, Some(&gkr_mask_records[idx].0), &gkr_mask_records[idx].1, ls, le, false,
        ));
    }

    let (mut m_priv, pub_total) = build_batched_linear_query_zk(
        cs, &layout, pub_inputs, &r_c, &r_bot, beta, gamma, lam_abc, &lam_p, &lam_q, &mask_checks,
    );
    let mut target_lin = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total
        + lam_sc1_s * s_r1 + lam_sc1_e * v_r1;
    for k in 0..LOGUP_BOT_K {
        target_lin += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    for (idx, &(_, _, s_mk, v_mk)) in gkr_mask_records.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        target_lin += ls * s_mk + le * v_mk;
    }
    if let (Some(ref bg_out), Some((lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval))) =
        (&bitgkr_out_opt, bg_lams)
    {
        target_lin += fold_bitgkr_linear_into_dense(
            &cs.sha_bitgkr, &layout, bg_out, lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval,
            &mut m_priv,
        );
    }

    #[cfg(debug_assertions)]
    {
        let mut chk_dot = G::ZERO;
        for (&mv, &wv) in m_priv.iter().zip(poly_w.iter()) {
            if mv != G::ZERO {
                chk_dot += mv.scale_fp(wv);
            }
        }
        assert_eq!(chk_dot, target_lin, "SC3-Fusion <m_priv, poly_w> != target_lin!");
    }

    // 6. ONE Chained Single-Poly Mixed-Field WHIR Opening Proof fusing BOTH `poly_w(r_zk)` AND `<m_priv, poly_w>`!
    let (scale_zk, u_zk) =
        mle_point_to_whir_pow_point(&r_zk).expect("r_zk sampled via challenge_ext_not_one");
    let claim_whir_zk = v_zk * scale_zk.inv();

    let (whir_proof, whir_res) = whir_prove_chained_mixed_dense::<G, P>(
        cfg,
        &mut tr,
        &poly_w,
        &tree_w,
        &u_zk,
        claim_whir_zk,
        &m_priv,
        target_lin,
    );
    drop(m_priv);
    zeroize_fp(&mut poly_w);
    zeroize_fp(&mut z_work);
    for (m_v, r_v) in logup_blind_mr.iter_mut() {
        zeroize_fp(std::slice::from_mut(m_v));
        zeroize_fp(std::slice::from_mut(r_v));
    }
    drop(mask_sc1);
    drop(mask_gkr);
    drop(mask_sca_opt);
    drop(mask_scb_opt);
    drop(rng);

    // 7. Serialize Complete Self-Contained Zero-Knowledge Proof!
    let mut out = Vec::with_capacity(whir_proof.len() + 14_000);
    out.extend_from_slice(&root_w[0..cfg.digest_bytes]);

    let sc1_start = out.len();
    pack_ext_slice(&[s_r1], &mut out);
    pack_ext_slice(&sc1_polys, &mut out);
    pack_ext_slice(&[v_a, v_b, v_c, v_r1], &mut out);
    let sc1_bytes = out.len() - sc1_start;

    let gkr_start = out.len();
    pack_ext_slice(&gkr_flat, &mut out);
    if let Some(ref bg_out) = bitgkr_out_opt {
        pack_ext_slice(&bg_out.wire_elems, &mut out);
    }
    let gkr_bytes = out.len() - gkr_start;

    let vzk_start = out.len();
    pack_ext_slice(&[v_zk], &mut out);
    let vzk_bytes = out.len() - vzk_start;

    out.extend_from_slice(&(whir_proof.len() as u32).to_le_bytes());
    out.extend_from_slice(&whir_proof);

    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let total_proof_bytes = out.len();
    (
        out,
        SpartanWhirStats {
            num_constraints: cs.constraints.len(),
            num_priv_vars: layout.num_priv,
            num_lookups: l_len,
            num_table_rows: t_len,
            log_w: cfg.num_vars,
            zk_blind_slots: layout.total_blind_slots,
            gkr_layers: num_up_layers + 1,
            total_proof_bytes,
            sumcheck_bytes: sc1_bytes + vzk_bytes,
            gkr_bytes,
            whir_bytes: whir_proof.len(),
            whir_merkle_bytes: whir_res.merkle_bytes,
            whir_leaf_bytes: whir_res.leaf_bytes,
            whir_final_bytes: whir_res.final_poly_bytes,
            prove_ms,
            verify_ms: 0.0,
        },
    )
}

/// Generic Mixed-Field Independent Byte-Level Verifier for **Zero-Knowledge** Spartan-WHIR + 5-ary/4-ary LogUp-GKR + Bit-GKR!
pub fn spartan_whir_verify_mixed<G: ExtField, P: ExtField>(
    cs: &ConstraintSystem,
    journal: &[u8],
    pub_inputs: &[Fp],
    cfg: &WhirConfig,
    proof: &[u8],
) -> Result<(), &'static str> {
    spartan_whir_verify_mixed_ref::<G, P>(VerifyCircuitRef::Cs(cs), journal, pub_inputs, cfg, proof)
}

fn spartan_whir_verify_mixed_ref<G: ExtField, P: ExtField>(
    circuit: VerifyCircuitRef<'_>,
    journal: &[u8],
    pub_inputs: &[Fp],
    cfg: &WhirConfig,
    proof: &[u8],
) -> Result<(), &'static str> {
    let (num_pub, num_constraints, l_len, layout, bitgkr_sched) = match circuit {
        VerifyCircuitRef::Cs(cs) => (
            cs.num_pub,
            cs.constraints.len(),
            cs.lookups.len(),
            ZkPolyLayout::compute_for_deg(cs, G::DEG),
            &cs.sha_bitgkr,
        ),
        VerifyCircuitRef::Vk(vk) => (
            vk.num_pub,
            vk.num_constraints,
            vk.num_lookups,
            ZkPolyLayout::compute_for_vk(vk, G::DEG),
            &vk.sha_bitgkr,
        ),
    };
    if pub_inputs.len() != num_pub {
        return Err("spartan: wrong public input length");
    }
    if cfg.ext_gkr_deg() as usize != G::DEG || cfg.ext_pcs_deg() as usize != P::DEG {
        return Err("spartan: extension field degree mismatch");
    }
    if cfg.num_vars != layout.log_w {
        return Err("spartan: cfg.num_vars mismatch with ZkPolyLayout");
    }
    validate_whir_config(cfg, layout.log_w as usize)?;
    let t_len = layout.t_len;
    let n_bot = logup_gkr_n_bot(l_len, t_len);
    let m_bot = n_bot.trailing_zeros() as usize;
    let m_top = logup_gkr_m_top(m_bot);
    let n_top = 1usize << m_top;

    let (logup_t, sc9_t, sc5_t, sc3_t, sc2_gkr_t) = match &cfg.sks {
        Some(s) => (s.logup_t, s.sc9_t, s.sc5_t, s.sc3_t, s.sc2_gkr_t),
        None => (0, 0, 0, 0, 0),
    };

    let mut pos = 0usize;
    let take_bytes = |p: &mut usize, len: usize| -> Result<&[u8], &'static str> {
        let end = p.checked_add(len).ok_or("spartan: offset overflow")?;
        if end > proof.len() {
            return Err("spartan: eof");
        }
        let s = &proof[*p..end];
        *p = end;
        Ok(s)
    };
    let take_ext = |p: &mut usize, cnt: usize| -> Result<Vec<G>, &'static str> {
        let (v, used) = unpack_ext_slice::<G>(&proof[*p..], cnt).ok_or("spartan: bad packed ext")?;
        *p = p.checked_add(used).ok_or("spartan: ext offset overflow")?;
        Ok(v)
    };

    let mut root_w = [0u8; 32];
    root_w[0..cfg.digest_bytes].copy_from_slice(take_bytes(&mut pos, cfg.digest_bytes)?);

    let dom_sep: &[u8] = if cfg.sks.is_some() {
        b"bip32-pq-zkp:zk-spartan-whir-bitgkr-sks:v7"
    } else {
        b"bip32-pq-zkp:zk-spartan-whir-bitgkr:v7"
    };
    let mut tr = Transcript::new(dom_sep);
    absorb_spartan_header_dims(&mut tr, num_pub, num_constraints, l_len, &layout, cfg);
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    if logup_t > 1 {
        tr.sks_stretch(logup_t, 1);
    }
    let beta = tr.challenge_ext::<G>();
    let gamma = tr.challenge_ext::<G>();

    // 1. Verify Zero-Knowledge Gruen `eq`-Factored Masked Sumcheck 1!
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let tau_c: Vec<G> = (0..layout.log_c).map(|_| tr.challenge_ext_nonzero::<G>()).collect();
    let s_r1 = take_ext(&mut pos, 1)?[0];
    tr.absorb_ext(0x48, s_r1);
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let rho_1 = tr.challenge_ext::<G>();

    let sc1 = take_ext(&mut pos, layout.log_c * SC1_DEG)?;
    let mut r_c = Vec::with_capacity(layout.log_c);
    let mut sum1 = rho_1 * s_r1;
    for (ch, &tk) in sc1.chunks_exact(SC1_DEG).zip(tau_c.iter()) {
        let (h0, h2) = (ch[0], ch[1]);
        let h1 = (sum1 - (G::ONE - tk) * h0) * tk.inv();
        tr.absorb_ext(0x40, h0);
        tr.absorb_ext(0x41, h2);
        if sc3_t > 1 {
            tr.sks_stretch(sc3_t, 1);
        }
        let r = tr.challenge_ext::<G>();
        r_c.push(r);
        sum1 = eval_deg2_012(h0, h1, h2, r);
    }
    let v_abcr = take_ext(&mut pos, 4)?;
    let (v_a, v_b, v_c, v_r1) = (v_abcr[0], v_abcr[1], v_abcr[2], v_abcr[3]);
    if (v_a * v_b - v_c) + rho_1 * v_r1 != sum1 {
        return Err("spartan: R1CS zero-check final evaluation failed");
    }
    tr.absorb_ext(0x50, v_a);
    tr.absorb_ext(0x51, v_b);
    tr.absorb_ext(0x52, v_c);
    tr.absorb_ext(0x53, v_r1);

    // 2. Verify Zero-Knowledge Gruen `eq`-Factored Masked 4-ary + 5-ary LogUp-GKR Tree!
    let mut expected_gkr_elems = 2 * n_top;
    let mut m_iter = m_top;
    while m_iter < m_bot {
        expected_gkr_elems += 1 + m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K + 1;
        m_iter += 2;
    }
    expected_gkr_elems += 1 + m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K + 1;

    let gkr_flat = take_ext(&mut pos, expected_gkr_elems)?;
    let mut gp = 0usize;

    let top_p = &gkr_flat[gp..gp + n_top];
    gp += n_top;
    let top_q = &gkr_flat[gp..gp + n_top];
    gp += n_top;

    let mut frac_sum = G::ZERO;
    for i in 0..n_top {
        if top_q[i] == G::ZERO {
            return Err("spartan: LogUp-GKR zero top denominator");
        }
        frac_sum += top_p[i] * top_q[i].inv();
    }
    if frac_sum != G::ZERO {
        return Err("spartan: LogUp-GKR top fractional sum != 0");
    }
    for &v in top_p {
        tr.absorb_ext(0x58, v);
    }
    for &v in top_q {
        tr.absorb_ext(0x59, v);
    }

    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let mut r_cur: Vec<G> = (0..m_top).map(|_| tr.challenge_ext_nonzero::<G>()).collect();
    let eq_top = build_eq_table(&r_cur);
    let mut claim_p = G::ZERO;
    let mut claim_q = G::ZERO;
    for i in 0..n_top {
        claim_p += top_p[i] * eq_top[i];
        claim_q += top_q[i] * eq_top[i];
    }

    let mut gkr_mask_records: Vec<(Vec<G>, Vec<G>, G, G)> = Vec::with_capacity(layout.gkr_mask_starts.len());
    let mut m_cur = m_top;
    while m_cur < m_bot {
        if sc2_gkr_t > 1 {
            tr.sks_stretch(sc2_gkr_t, 1);
        }
        let lam = tr.challenge_ext::<G>();
        let s_mk = gkr_flat[gp];
        gp += 1;
        tr.absorb_ext(0x5A, s_mk);
        if sc2_gkr_t > 1 {
            tr.sks_stretch(sc2_gkr_t, 1);
        }
        let rho_mk = tr.challenge_ext::<G>();

        let sc_slice = &gkr_flat[gp..gp + m_cur * LOGUP_UP_DEG];
        gp += m_cur * LOGUP_UP_DEG;
        let mut r_next = Vec::with_capacity(m_cur);
        let mut run_sum = claim_p + lam * claim_q + rho_mk * s_mk;
        for (ch, &tk) in sc_slice.chunks_exact(LOGUP_UP_DEG).zip(r_cur.iter()) {
            let mut h = [G::ZERO; LOGUP_UP_DEG + 1];
            h[0] = ch[0];
            h[1] = (run_sum - (G::ONE - tk) * h[0]) * tk.inv();
            tr.absorb_ext(0x60, h[0]);
            for t in 2..=LOGUP_UP_DEG {
                h[t] = ch[t - 1];
                tr.absorb_ext(0x61, h[t]);
            }
            if sc5_t > 1 {
                tr.sks_stretch(sc5_t, 1);
            }
            let r = tr.challenge_ext_nonzero::<G>();
            r_next.push(r);
            run_sum = eval_deg_n::<G, { LOGUP_UP_DEG + 1 }>(&h, r);
        }
        let vp: [G; LOGUP_UP_K] = gkr_flat[gp..gp + LOGUP_UP_K].try_into().unwrap();
        gp += LOGUP_UP_K;
        let vq: [G; LOGUP_UP_K] = gkr_flat[gp..gp + LOGUP_UP_K].try_into().unwrap();
        gp += LOGUP_UP_K;
        let v_mk = gkr_flat[gp];
        gp += 1;

        let (gp_val, gq_val) = eval_frac_gate::<G, LOGUP_UP_K>(&vp, &vq);
        if (gp_val + lam * gq_val) + rho_mk * v_mk != run_sum {
            return Err("spartan: LogUp-GKR 4-ary layer check failed");
        }
        for k in 0..LOGUP_UP_K {
            tr.absorb_ext(0x62, vp[k]);
            tr.absorb_ext(0x63, vq[k]);
        }
        tr.absorb_ext(0x66, v_mk);
        gkr_mask_records.push((r_cur.clone(), r_next.clone(), s_mk, v_mk));

        if sc2_gkr_t > 1 {
            tr.sks_stretch(sc2_gkr_t, 1);
        }
        let u0 = tr.challenge_ext_nonzero::<G>();
        let u1 = tr.challenge_ext_nonzero::<G>();
        let o0 = G::ONE - u0;
        let o1 = G::ONE - u1;
        let w = [o0 * o1, u0 * o1, o0 * u1, u0 * u1];
        claim_p = w[0] * vp[0] + w[1] * vp[1] + w[2] * vp[2] + w[3] * vp[3];
        claim_q = w[0] * vq[0] + w[1] * vq[1] + w[2] * vq[2] + w[3] * vq[3];
        let mut next_r = Vec::with_capacity(m_cur + 2);
        next_r.push(u0);
        next_r.push(u1);
        next_r.extend_from_slice(&r_next);
        r_cur = next_r;
        m_cur += 2;
    }

    // Bottom 5-ary GKR layer
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let lam_bot = tr.challenge_ext::<G>();
    let s_mk_bot = gkr_flat[gp];
    gp += 1;
    tr.absorb_ext(0x5A, s_mk_bot);
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let rho_bot = tr.challenge_ext::<G>();

    let bot_sc = &gkr_flat[gp..gp + m_bot * LOGUP_BOT_DEG];
    gp += m_bot * LOGUP_BOT_DEG;
    let mut r_bot = Vec::with_capacity(m_bot);
    let mut run_bot = claim_p + lam_bot * claim_q + rho_bot * s_mk_bot;
    for (ch, &tk) in bot_sc.chunks_exact(LOGUP_BOT_DEG).zip(r_cur.iter()) {
        let mut h = [G::ZERO; LOGUP_BOT_DEG + 1];
        h[0] = ch[0];
        h[1] = (run_bot - (G::ONE - tk) * h[0]) * tk.inv();
        tr.absorb_ext(0x60, h[0]);
        for t in 2..=LOGUP_BOT_DEG {
            h[t] = ch[t - 1];
            tr.absorb_ext(0x61, h[t]);
        }
        if sc5_t > 1 {
            tr.sks_stretch(sc5_t, 1);
        }
        let r = tr.challenge_ext_nonzero::<G>();
        r_bot.push(r);
        run_bot = eval_deg_n::<G, { LOGUP_BOT_DEG + 1 }>(&h, r);
    }
    let vp_bot: [G; LOGUP_BOT_K] = gkr_flat[gp..gp + LOGUP_BOT_K].try_into().unwrap();
    gp += LOGUP_BOT_K;
    let vq_bot: [G; LOGUP_BOT_K] = gkr_flat[gp..gp + LOGUP_BOT_K].try_into().unwrap();
    gp += LOGUP_BOT_K;
    let v_mk_bot = gkr_flat[gp];
    gp += 1;
    debug_assert_eq!(gp, gkr_flat.len());

    let (gp_bot, gq_bot) = eval_frac_gate::<G, LOGUP_BOT_K>(&vp_bot, &vq_bot);
    if (gp_bot + lam_bot * gq_bot) + rho_bot * v_mk_bot != run_bot {
        return Err("spartan: LogUp-GKR 5-ary bottom layer check failed");
    }
    for k in 0..LOGUP_BOT_K {
        tr.absorb_ext(0x64, vp_bot[k]);
        tr.absorb_ext(0x65, vq_bot[k]);
    }
    tr.absorb_ext(0x66, v_mk_bot);
    gkr_mask_records.push((r_cur.clone(), r_bot.clone(), s_mk_bot, v_mk_bot));

    // 2b. Verify 3-Bit SHA Bit-GKR (Sumcheck A + Sumcheck B)!
    let bitgkr_vout_opt = if layout.has_bitgkr {
        let bg_wire = take_ext(&mut pos, bitgkr_sched.wire_ext_len())?;
        Some(verify_sha_bitgkr(bitgkr_sched, &bg_wire, sc9_t, sc5_t, sc2_gkr_t, &mut tr)?)
    } else {
        None
    };

    // 3. SC3-Fusion: Replay batching challenges + `v_zk`, compute `pub_total`, and verify ONE Fused WHIR Proof!
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let lam_abc = [tr.challenge_ext::<G>(), tr.challenge_ext::<G>(), tr.challenge_ext::<G>()];
    let lam_p: [G; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_ext::<G>());
    let lam_q: [G; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_ext::<G>());
    let lam_sc1_s = tr.challenge_ext::<G>();
    let lam_sc1_e = tr.challenge_ext::<G>();
    let mut gkr_lams = Vec::with_capacity(gkr_mask_records.len());
    for _ in 0..gkr_mask_records.len() {
        gkr_lams.push((tr.challenge_ext::<G>(), tr.challenge_ext::<G>()));
    }
    let bg_lams = if layout.has_bitgkr {
        Some((
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
            tr.challenge_ext::<G>(),
        ))
    } else {
        None
    };

    let r_zk: Vec<G> = (0..layout.log_w).map(|_| tr.challenge_ext_not_one::<G>()).collect();
    let v_zk = take_ext(&mut pos, 1)?[0];
    tr.absorb_ext(0x56, v_zk);

    let len_w = u32::from_le_bytes(take_bytes(&mut pos, 4)?.try_into().unwrap()) as usize;
    let whir_bytes = take_bytes(&mut pos, len_w)?;
    if pos != proof.len() {
        return Err("spartan: trailing bytes in proof");
    }

    let eq_c = build_eq_table(&r_c);
    let eq_b = build_eq_table(&r_bot);
    let pub_total = match circuit {
        VerifyCircuitRef::Cs(cs) => compute_batched_pub_total_zk(
            cs, &layout, pub_inputs, &eq_c, &eq_b, beta, gamma, lam_abc, &lam_p, &lam_q,
        ),
        VerifyCircuitRef::Vk(vk) => compute_batched_pub_total_vk(
            vk, &layout, pub_inputs, &eq_c, &eq_b, beta, gamma, lam_abc, &lam_p, &lam_q,
        ),
    };

    let mut target_lin = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total
        + lam_sc1_s * s_r1 + lam_sc1_e * v_r1;
    for k in 0..LOGUP_BOT_K {
        target_lin += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    for (idx, &(_, _, s_mk, v_mk)) in gkr_mask_records.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        target_lin += ls * s_mk + le * v_mk;
    }
    if let (Some(ref vout), Some((lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval))) =
        (&bitgkr_vout_opt, bg_lams)
    {
        target_lin += lam_rhs * (vout.s_masked_a - vout.pub_rhs)
            + lam_stream * (vout.sum_gamma_c - vout.bsw.pub_const - vout.s_masked_b)
            + lam_d * vout.v_d
            + lam_ma_eval * vout.v_ma
            + lam_mb_eval * vout.v_mb;
    }

    let mut mask_checks: Vec<(usize, usize, usize, Option<&[G]>, &[G], G, G, bool)> =
        Vec::with_capacity(1 + gkr_mask_records.len());
    mask_checks.push((
        layout.sc1_mask_start, layout.log_c, SC1_DEG, Some(&tau_c), &r_c, lam_sc1_s, lam_sc1_e, true,
    ));
    for (idx, &(start_slot, m_l, deg_l)) in layout.gkr_mask_starts.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        mask_checks.push((
            start_slot, m_l, deg_l, Some(&gkr_mask_records[idx].0), &gkr_mask_records[idx].1, ls, le, false,
        ));
    }

    let (scale_zk, u_zk) = mle_point_to_whir_pow_point(&r_zk)?;
    whir_verify_chained_mixed_fused::<G, P, _>(
        cfg,
        &mut tr,
        &root_w,
        &u_zk,
        v_zk * scale_zk.inv(),
        target_lin,
        |all_alphas: &[P], final_coeffs: &[P], u_basis: &[P]| -> P {
            let folded_vars = all_alphas.len();
            let eq_lo = build_eq_table(all_alphas);
            let mut acc = match circuit {
                VerifyCircuitRef::Cs(cs) => eval_batched_priv_at_folded_zk(
                    cs, &layout, &eq_c, &eq_b, gamma, lam_abc, &lam_p, &lam_q, &mask_checks,
                    &eq_lo, final_coeffs, folded_vars, u_basis,
                ),
                VerifyCircuitRef::Vk(vk) => eval_batched_priv_at_folded_vk(
                    vk, &layout, &eq_c, &eq_b, gamma, lam_abc, &lam_p, &lam_q, &mask_checks,
                    &eq_lo, final_coeffs, folded_vars, u_basis,
                ),
            };
            if let (Some(ref vout), Some((lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval))) =
                (&bitgkr_vout_opt, bg_lams)
            {
                acc += eval_bitgkr_linear_at_folded(
                    bitgkr_sched, &layout, vout, lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval,
                    &eq_lo, final_coeffs, folded_vars, u_basis,
                );
            }
            acc
        },
        whir_bytes,
    )?;

    Ok(())
}

/// Auto-dispatching **Zero-Knowledge** Spartan-WHIR Prover (handles `Fp5+Fp5`, `Fp5+Fp6`, and `Fp6+Fp7`!).
pub fn spartan_whir_prove(
    cs: &ConstraintSystem,
    journal: &[u8],
    cfg: &WhirConfig,
) -> (Vec<u8>, SpartanWhirStats) {
    match (cfg.ext_gkr_deg(), cfg.ext_pcs_deg()) {
        (5, 5) => spartan_whir_prove_mixed::<Fp5, Fp5>(cs, journal, cfg),
        (5, 6) => spartan_whir_prove_mixed::<Fp5, Fp6>(cs, journal, cfg),
        (6, 7) => spartan_whir_prove_mixed::<Fp6, Fp7>(cs, journal, cfg),
        (g, p) => panic!("unsupported extension field pair (Fp{}, Fp{})", g, p),
    }
}

/// Auto-dispatching **Zero-Knowledge** Spartan-WHIR Verifier (handles `Fp5+Fp5`, `Fp5+Fp6`, and `Fp6+Fp7`!).
pub fn spartan_whir_verify(
    cs: &ConstraintSystem,
    journal: &[u8],
    pub_inputs: &[Fp],
    cfg: &WhirConfig,
    proof: &[u8],
) -> Result<(), &'static str> {
    match (cfg.ext_gkr_deg(), cfg.ext_pcs_deg()) {
        (5, 5) => spartan_whir_verify_mixed::<Fp5, Fp5>(cs, journal, pub_inputs, cfg, proof),
        (5, 6) => spartan_whir_verify_mixed::<Fp5, Fp6>(cs, journal, pub_inputs, cfg, proof),
        (6, 7) => spartan_whir_verify_mixed::<Fp6, Fp7>(cs, journal, pub_inputs, cfg, proof),
        _ => Err("spartan: unsupported extension field degree pair"),
    }
}

/// Auto-dispatching **Zero-Knowledge** Spartan-WHIR Verifier operating directly on a compact CSR `VerifierKey` (`vk.bin`)!
pub fn spartan_whir_verify_vk(
    vk: &VerifierKey,
    journal: &[u8],
    pub_inputs: &[Fp],
    cfg: &WhirConfig,
    proof: &[u8],
) -> Result<(), &'static str> {
    match (cfg.ext_gkr_deg(), cfg.ext_pcs_deg()) {
        (5, 5) => spartan_whir_verify_mixed_ref::<Fp5, Fp5>(VerifyCircuitRef::Vk(vk), journal, pub_inputs, cfg, proof),
        (5, 6) => spartan_whir_verify_mixed_ref::<Fp5, Fp6>(VerifyCircuitRef::Vk(vk), journal, pub_inputs, cfg, proof),
        (6, 7) => spartan_whir_verify_mixed_ref::<Fp6, Fp7>(VerifyCircuitRef::Vk(vk), journal, pub_inputs, cfg, proof),
        _ => Err("spartan: unsupported extension field degree pair"),
    }
}

/// Number of independent randomized query/challenge trials run per profile in `verify_whir_zk_joint_rank`.
pub const ZK_JOINT_RANK_TRIALS: usize = 16;

/// Compute exact RREF nullspace basis `N ∈ F_p^{(16 - P::DEG) × 16}` of the `P::DEG × 16` base-field
/// folding map `E[d][t] = eq(alphas_0[0..4], t).coeffs()[d]`!
fn compute_local_fp_kernel_16<P: ExtField>(eq_local: &[P]) -> (Vec<usize>, Vec<[Fp; 16]>) {
    debug_assert_eq!(eq_local.len(), 16);
    let deg = P::DEG;
    let k_dim = 16 - deg;
    let mut mat = vec![[Fp::ZERO; 16]; deg];
    for t in 0..16 {
        let c = eq_local[t].coeffs();
        for d in 0..deg {
            mat[d][t] = c[d];
        }
    }
    let mut piv_cols = vec![0usize; deg];
    let mut is_piv = [false; 16];
    let mut r = 0usize;
    for col in 0..16 {
        if r == deg {
            break;
        }
        let Some(piv_rel) = (r..deg).position(|row| mat[row][col] != Fp::ZERO) else {
            continue;
        };
        let piv = r + piv_rel;
        mat.swap(r, piv);
        let inv_p = mat[r][col].inv();
        for c in col..16 {
            mat[r][c] *= inv_p;
        }
        for row in 0..deg {
            if row != r && mat[row][col] != Fp::ZERO {
                let f = mat[row][col];
                for c in col..16 {
                    let pv = mat[r][c];
                    mat[row][c] -= f * pv;
                }
            }
        }
        piv_cols[r] = col;
        is_piv[col] = true;
        r += 1;
    }
    assert_eq!(r, deg, "eq(alphas_0[0..4]) must span F_{{p^{}}} over F_p", deg);

    let mut free_cols = Vec::with_capacity(k_dim);
    for col in 0..16 {
        if !is_piv[col] {
            free_cols.push(col);
        }
    }
    assert_eq!(free_cols.len(), k_dim);

    let mut basis = vec![[Fp::ZERO; 16]; k_dim];
    for k in 0..k_dim {
        let fc = free_cols[k];
        basis[k][fc] = Fp::ONE;
        for row in 0..deg {
            basis[k][piv_cols[row]] = -mat[row][fc];
        }
    }
    #[cfg(debug_assertions)]
    for k in 0..k_dim {
        let mut acc = P::ZERO;
        for t in 0..16 {
            acc += eq_local[t].scale_fp(basis[k][t]);
        }
        assert_eq!(acc, P::ZERO, "kernel basis vector must fold to 0 in E_pcs!");
    }
    (free_cols, basis)
}

/// Compute exact folded query point `y = x_0^{2^{fold_k}}` for `leaf_idx` in ANY multi-coset
/// domain `3^c * H_{dom_base_log2}` (`0 <= c < coset_count <= 127`, `dom_base_log2 <= 24`)!
#[inline]
fn whir_folded_query_point_multi(leaf_idx: usize, dom_base_log2: u32, coset_count: usize, fold_k: u32) -> Fp {
    let local_bits = dom_base_log2 - fold_k;
    let coset_c = leaf_idx >> local_bits;
    debug_assert!(coset_c < coset_count);
    let local_l = leaf_idx & ((1usize << local_bits) - 1);
    let shift = if coset_c == 0 {
        Fp::ONE
    } else {
        Fp(KOALA_W).pow(coset_c as u64)
    };
    let w_dom = Fp::two_adic_root(dom_base_log2);
    let e0 = bit_reverse(local_l, local_bits) as u64;
    let x0 = shift * w_dom.pow(e0);
    x0.pow(1u64 << fold_k)
}

/// Generic Mixed-Field single-trial HVZK joint-rank audit (`G = E_gkr`, `P = E_pcs`):
/// executes BOTH Layer-1 exact `F_p` kernel Gaussian elimination (`(16 - P::DEG) * 1,024` dims) AND
/// Layer-2 exact multi-round `P` Gaussian elimination (`1,024` blind `f_1` cols) on the ACTUAL
/// multi-coset domains (`H_24`, half-step `H_23`, `H_21`), including Mixed-Field base-field
/// decomposition AND `extra_sparse` CFS17 `R_sc3` mask perturbation!
fn verify_whir_zk_joint_rank_single_trial<G: ExtField, P: ExtField>(
    cfg: &WhirConfig,
    trial: usize,
) -> (usize, usize, usize) {
    assert!(cfg.num_vars >= 17, "subcube ZK rank audit requires num_vars >= 17");
    let deg_g = G::DEG;
    let deg_p = P::DEG;
    let k_dim = 16 - deg_p;
    let is_mixed = deg_g != deg_p;
    let log_w = cfg.num_vars as usize;
    let lo_bits = log_w - 10;
    let slice_sz = 1usize << lo_bits;
    let subcubes_per_slice = slice_sz / 16;
    let n_rounds = cfg.fold_ks.len();
    let k0 = cfg.fold_ks[0] as usize;
    let q0 = cfg.queries[0];
    let coset0 = 1usize << k0;
    let n_sub = coset0 / 16;
    let per_slice_f1 = slice_sz >> k0;
    let num_blind = ZkPolyLayout::SUBCUBE_SLICES;

    let mut tr = Transcript::new(b"bip32-pq-zkp:zk-joint-rank-trial:v1");
    tr.absorb_bytes(0x01, cfg.name.as_bytes());
    tr.absorb_bytes(0x02, &(trial as u64).to_le_bytes());

    let alphas_0: Vec<P> = (0..k0).map(|_| tr.challenge_ext::<P>()).collect();
    let eq_local = build_eq_table(&alphas_0[0..4]);
    let eq_upper = build_eq_table(&alphas_0[4..k0]);
    let r_w: Vec<G> = (0..log_w).map(|_| tr.challenge_ext_not_one::<G>()).collect();
    let (_scale_w, u_w) =
        mle_point_to_whir_pow_point(&r_w).expect("r_w sampled via challenge_ext_not_one");
    let pow_uw_lo = build_pow_eq_table(&u_w[0..lo_bits]);
    let pow_uw_hi = build_pow_eq_table(&u_w[lo_bits..log_w]);

    let n_w = 1usize << log_w;
    let data_per_slice = slice_sz - ZkPolyLayout::SUBCUBE_BLIND_LEN;
    let audit_log_c = 15usize;
    let sc1_mask_start = if log_w == 18 {
        213_108
    } else if log_w == 17 {
        102_000
    } else {
        (num_blind - 2) * data_per_slice
    };
    let audit_layout = ZkPolyLayout {
        log_w: cfg.num_vars,
        n_w,
        deg_gkr: deg_g,
        has_bitgkr: true,
        bitgkr_log_r: 11,
        bitgkr_scb_vars: 17,
        slice_sz,
        blind_per_slice: ZkPolyLayout::SUBCUBE_BLIND_LEN,
        data_per_slice,
        num_priv: 0,
        t_len: 0,
        logup_blind_start: 0,
        bitgkr_d_blind_start: 0,
        sca_mask_start: 0,
        scb_mask_start: 0,
        log_c: audit_log_c,
        gkr_mask_starts: Vec::new(),
        sc1_mask_start,
        total_blind_slots: num_blind * ZkPolyLayout::SUBCUBE_BLIND_LEN,
    };
    let tau_c_aud: Vec<G> = (0..audit_log_c).map(|_| tr.challenge_ext_nonzero::<G>()).collect();
    let r_c_aud: Vec<G> = (0..audit_log_c).map(|_| tr.challenge_ext::<G>()).collect();
    let lam_sc1_s = tr.challenge_ext::<G>();
    let lam_sc1_e = tr.challenge_ext::<G>();
    let gamma_extra = tr.challenge_ext::<G>();
    let extra_terms = cfs_mask_linear_terms_split_a0(
        &audit_layout,
        audit_layout.sc1_mask_start,
        audit_log_c,
        SC1_DEG,
        Some(&tau_c_aud),
        &r_c_aud,
        lam_sc1_s,
        lam_sc1_e,
    );
    for &(p_idx, _) in &extra_terms {
        let c = p_idx / slice_sz;
        let off = p_idx % slice_sz;
        let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
        assert!(
            !(bs..bs + ZkPolyLayout::SUBCUBE_BLIND_LEN).contains(&off),
            "extra_sparse term at physical index {} overlapped blind subcube [{}..{}) in slice {}",
            p_idx,
            bs,
            bs + ZkPolyLayout::SUBCUBE_BLIND_LEN,
            c
        );
    }

    // Mixed-Field bridge combiner `gamma_mix ∈ P` (when `is_mixed`): `lift_g_to_p(x)` maps `G -> P`!
    let mut gmix_pows = Vec::with_capacity(deg_g);
    if is_mixed {
        let gamma_mix = tr.challenge_ext::<P>();
        let mut gp = P::ONE;
        for _ in 0..deg_g {
            gmix_pows.push(gp);
            gp *= gamma_mix;
        }
    }
    let lift_g_to_p = |x: G| -> P {
        if !is_mixed {
            P::from_coeffs(x.coeffs())
        } else {
            let c = x.coeffs();
            let mut acc = P::from_fp(c[0]);
            for d in 1..deg_g {
                acc += gmix_pows[d].scale_fp(c[d]);
            }
            acc
        }
    };

    // Sample `q_0` distinct random Round-0 leaf indices from the ACTUAL multi-coset Round-0 domain!
    let (dom0_base, cosets0) = cfg.round_domain(0, cfg.num_vars);
    let num_leaves_0 = cfg.round_num_leaves(0, cfg.num_vars);
    let mut y0_leaves = Vec::with_capacity(q0);
    while y0_leaves.len() < q0 {
        let leaf_idx = tr.challenge_indices_mod(1, num_leaves_0)[0];
        if !y0_leaves.contains(&leaf_idx) {
            y0_leaves.push(leaf_idx);
        }
    }
    let y0_pts: Vec<Fp> = y0_leaves
        .iter()
        .map(|&leaf_idx| whir_folded_query_point_multi(leaf_idx, dom0_base, cosets0, cfg.fold_ks[0]))
        .collect();

    // =========================================================================
    // LAYER 1: EXACT `F_p` GAUSSIAN ELIMINATION ON THE `(16 - deg_p) * 1,024`-DIM KERNEL `ker(E)`
    // =========================================================================
    let (free_cols, kernel_basis) = compute_local_fp_kernel_16(&eq_local);

    let mut sub_slices: Vec<Vec<usize>> = vec![Vec::new(); n_sub];
    for c in 0..num_blind {
        let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
        sub_slices[(bs % coset0) / 16].push(c);
    }
    let m_blk = q0 + 4;
    let n_blocks = n_sub * k_dim;
    let mut sel_slices: Vec<Vec<usize>> = Vec::with_capacity(n_sub);
    for sub in 0..n_sub {
        assert!(
            sub_slices[sub].len() >= m_blk,
            "Layer-1 sub-block {} has {} slices < q_0+4={}",
            sub, sub_slices[sub].len(), m_blk
        );
        sel_slices.push(sub_slices[sub][..m_blk].to_vec());
    }

    let total_sel_cols = n_blocks * m_blk;
    let two = P::from_fp(Fp::TWO);
    let inv_two = two.inv();

    // Helper: compute exact F_p row rank and pivot row indices via incremental Gaussian elimination.
    let fp_row_basis = |rows: &[Vec<Fp>]| -> (usize, Vec<usize>) {
        if rows.is_empty() {
            return (0, Vec::new());
        }
        let ncols = rows[0].len();
        let mut basis: Vec<(usize, Vec<Fp>)> = Vec::new();
        let mut piv_rows: Vec<usize> = Vec::new();
        for (r_idx, row) in rows.iter().enumerate() {
            let mut v = row.clone();
            for (pc, bv) in &basis {
                let f = v[*pc];
                if f != Fp::ZERO {
                    for j in *pc..ncols {
                        v[j] -= f * bv[j];
                    }
                }
            }
            if let Some(pc) = (0..ncols).find(|&j| v[j] != Fp::ZERO) {
                let inv = v[pc].inv();
                for j in pc..ncols {
                    v[j] *= inv;
                }
                basis.push((pc, v));
                piv_rows.push(r_idx);
            }
        }
        (basis.len(), piv_rows)
    };

    // Evaluate `[end_cur_sum, sc3, r0_g0, r0_g2, r1_g0, r1_g2, r2_g0, r2_g2, r3_g0, r3_g2]` (10 * deg_p rows)
    // on a single 16-Fp local vector `f_vals` against `w_loc`.
    let eval_local_16 = |w_loc: &[P; 16], f_vals: &[Fp; 16]| -> Vec<Fp> {
        let mut out = vec![Fp::ZERO; 10 * deg_p];
        let mut f_loc = [P::ZERO; 16];
        let mut cur_sum = P::ZERO;
        for t in 0..16 {
            f_loc[t] = P::from_fp(f_vals[t]);
            cur_sum += w_loc[t] * f_loc[t];
        }
        out[deg_p..2 * deg_p].copy_from_slice(cur_sum.coeffs());
        let mut w_cur = *w_loc;
        let mut cur_len = 16usize;
        for rd in 0..4 {
            let half = cur_len / 2;
            let mut g0 = P::ZERO;
            let mut g2 = P::ZERO;
            for i in 0..half {
                let w0 = w_cur[2 * i];
                let w1 = w_cur[2 * i + 1];
                let w2 = two * w1 - w0;
                let f0 = f_loc[2 * i];
                let f1 = f_loc[2 * i + 1];
                let f2 = two * f1 - f0;
                g0 += w0 * f0;
                g2 += w2 * f2;
            }
            let g1 = cur_sum - g0;
            out[(2 + 2 * rd) * deg_p..(3 + 2 * rd) * deg_p].copy_from_slice(g0.coeffs());
            out[(3 + 2 * rd) * deg_p..(4 + 2 * rd) * deg_p].copy_from_slice(g2.coeffs());
            let a = alphas_0[rd];
            let oma = P::ONE - a;
            let l0 = (a - P::ONE) * (a - two) * inv_two;
            let l1 = -a * (a - two);
            let l2 = a * (a - P::ONE) * inv_two;
            cur_sum = l0 * g0 + l1 * g1 + l2 * g2;
            for i in 0..half {
                w_cur[i] = oma * w_cur[2 * i] + a * w_cur[2 * i + 1];
                f_loc[i] = oma * f_loc[2 * i] + a * f_loc[2 * i + 1];
            }
            cur_len = half;
        }
        out[0..deg_p].copy_from_slice(cur_sum.coeffs());
        out
    };

    // Determine exact witness-space independent dense rows beyond `end_cur_sum` (Layer 2)
    // across ALL 16 standard basis vectors `e_0..e_15` of `F_p^{16}` (zero hardcoded assumptions!).
    let n_ref_slices = 12usize.min(sel_slices[0].len());
    let n_ref_cols = n_ref_slices * 16;
    let mut full16_rows = vec![vec![Fp::ZERO; n_ref_cols]; 10 * deg_p];
    for si in 0..n_ref_slices {
        let c = sel_slices[0][si];
        let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
        let hi = pow_uw_hi[c];
        let mut w_loc = [P::ZERO; 16];
        for t in 0..16 {
            w_loc[t] = lift_g_to_p(hi * pow_uw_lo[bs + t]);
        }
        for t in 0..16 {
            let mut e_t = [Fp::ZERO; 16];
            e_t[t] = Fp::ONE;
            let v = eval_local_16(&w_loc, &e_t);
            let col = si * 16 + t;
            for r_i in 0..10 * deg_p {
                full16_rows[r_i][col] = v[r_i];
            }
        }
    }
    let (_, full16_pivs) = fp_row_basis(&full16_rows);
    // Rows `0..deg_p` are `end_cur_sum` (audited in Layer 2 on `f_1`); all pivot rows `>= deg_p`
    // MUST be spanned at full rank by `ker(E)` after Schur-complementing out all `n_blocks * q0` openings!
    let indep_dense_idxs: Vec<usize> = full16_pivs.into_iter().filter(|&r| r >= deg_p).collect();
    let n_dense = indep_dense_idxs.len();
    assert!(
        n_dense >= 4 * deg_g,
        "unexpectedly small independent Round-0 dense row count {} for '{}'",
        n_dense,
        cfg.name
    );

    let mut dense_rows: Vec<Vec<Fp>> = vec![vec![Fp::ZERO; total_sel_cols]; n_dense];
    for sub in 0..n_sub {
        for (si, &c) in sel_slices[sub].iter().enumerate() {
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            let hi = pow_uw_hi[c];
            let mut w_loc = [P::ZERO; 16];
            for t in 0..16 {
                w_loc[t] = lift_g_to_p(hi * pow_uw_lo[bs + t]);
            }
            for k in 0..k_dim {
                let col = (sub * k_dim + k) * m_blk + si;
                let v = eval_local_16(&w_loc, &kernel_basis[k]);
                for d in 0..deg_p {
                    assert_eq!(v[d], Fp::ZERO, "ker(E) failed to vanish after 4 Round-0 folds");
                }
                for (row_out, &src_r) in indep_dense_idxs.iter().enumerate() {
                    dense_rows[row_out][col] = v[src_r];
                }
            }
        }
    }

    let mut schur_cols = Vec::with_capacity(n_blocks * 4);
    let mut layer1_rank = 0usize;
    for sub in 0..n_sub {
        let mut blk_exps = Vec::with_capacity(m_blk);
        for &c in &sel_slices[sub] {
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            blk_exps.push((c * per_slice_f1 + (bs >> k0)) as u64);
        }
        let mut v_blk = vec![vec![Fp::ZERO; m_blk]; q0];
        for qi in 0..q0 {
            let y = y0_pts[qi];
            for si in 0..m_blk {
                v_blk[qi][si] = y.pow(blk_exps[si]);
            }
        }
        let mut blk_pivs = Vec::with_capacity(q0);
        let mut is_bp = vec![false; m_blk];
        let mut br = 0usize;
        for c_i in 0..m_blk {
            if br == q0 {
                break;
            }
            let Some(pr) = (br..q0).position(|row| v_blk[row][c_i] != Fp::ZERO) else {
                continue;
            };
            v_blk.swap(br, br + pr);
            let inv_p = v_blk[br][c_i].inv();
            for cc in c_i..m_blk {
                v_blk[br][cc] *= inv_p;
            }
            for row in 0..q0 {
                if row != br && v_blk[row][c_i] != Fp::ZERO {
                    let f = v_blk[row][c_i];
                    for cc in c_i..m_blk {
                        let pv = v_blk[br][cc];
                        v_blk[row][cc] -= f * pv;
                    }
                }
            }
            blk_pivs.push(c_i);
            is_bp[c_i] = true;
            br += 1;
        }
        assert_eq!(
            br, q0,
            "Layer-1 F_p Vandermonde rank failure on sub-block {} (trial {}): {} < {}",
            sub, trial, br, q0
        );
        layer1_rank += k_dim * q0;

        for k in 0..k_dim {
            let _ = free_cols[k];
            let col_base = (sub * k_dim + k) * m_blk;
            for dr in dense_rows.iter_mut() {
                for (row_i, &pcol) in blk_pivs.iter().enumerate() {
                    let f = dr[col_base + pcol];
                    if f != Fp::ZERO {
                        for cc in 0..m_blk {
                            dr[col_base + cc] -= f * v_blk[row_i][cc];
                        }
                    }
                }
            }
            for cc in 0..m_blk {
                if !is_bp[cc] {
                    schur_cols.push(col_base + cc);
                }
            }
        }
    }

    let n_dense = dense_rows.len();
    let n_scols = schur_cols.len();
    let mut s_mat: Vec<Vec<Fp>> = dense_rows
        .iter()
        .map(|dr| schur_cols.iter().map(|&c| dr[c]).collect())
        .collect();
    let mut dense_rank = 0usize;
    for col in 0..n_scols {
        if dense_rank == n_dense {
            break;
        }
        let Some(pr) = (dense_rank..n_dense).position(|row| s_mat[row][col] != Fp::ZERO) else {
            continue;
        };
        s_mat.swap(dense_rank, dense_rank + pr);
        let inv_p = s_mat[dense_rank][col].inv();
        for cc in col..n_scols {
            s_mat[dense_rank][cc] *= inv_p;
        }
        let (top, bot) = s_mat.split_at_mut(dense_rank + 1);
        let prow = &top[dense_rank];
        for r in bot.iter_mut() {
            let f = r[col];
            if f != Fp::ZERO {
                for cc in col..n_scols {
                    r[cc] -= f * prow[cc];
                }
            }
        }
        dense_rank += 1;
    }
    let layer1_total_rows = n_blocks * q0 + n_dense;
    layer1_rank += dense_rank;
    assert_eq!(
        layer1_rank, layer1_total_rows,
        "Layer-1 F_p kernel Gaussian elimination FAILED for '{}' (trial {}): rank {} < {} rows!",
        cfg.name, trial, layer1_rank, layer1_total_rows
    );

    // =========================================================================
    // LAYER 1B: EXACT `K_extra` ZERO-LEAK AUDIT UNDER DENSE SC3-FUSION `M` (`rd = 0..k0-1` `g_r(0), g_r(2)`)
    // Proves `[WHIR blinds | K_extra (19 zero-sum a0 splits of mask_sc1)]` spans 100% of the FULL
    // witness space even with arbitrary worst-case dense non-rank-1 `M` on all data slots!
    // =========================================================================
    {
        let mut active_blocks: Vec<usize> = extra_terms.iter().map(|&(p_idx, _)| p_idx >> k0).collect();
        for sub in 0..n_sub {
            let c = sel_slices[sub][0];
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            active_blocks.push((c * slice_sz + bs) >> k0);
        }
        active_blocks.sort_unstable();
        active_blocks.dedup();
        let n_act = active_blocks.len();
        let mut touched_by_sc1 = vec![false; n_act * coset0];
        let mut blk_weights: Vec<Vec<P>> = Vec::with_capacity(n_act);
        for &blk in &active_blocks {
            let base_p = blk << k0;
            let c = base_p / slice_sz;
            let off0 = base_p % slice_sz;
            let hi = pow_uw_hi[c];
            let mut w_b = Vec::with_capacity(coset0);
            for t in 0..coset0 {
                w_b.push(lift_g_to_p(hi * pow_uw_lo[off0 + t]));
            }
            blk_weights.push(w_b);
        }
        for &(p_idx, coeff) in &extra_terms {
            let blk = p_idx >> k0;
            let bi = active_blocks.binary_search(&blk).unwrap();
            let t = p_idx & (coset0 - 1);
            blk_weights[bi][t] += lift_g_to_p(gamma_extra * coeff);
            touched_by_sc1[bi * coset0 + t] = true;
        }
        // Inject arbitrary dense random `M` weights onto EVERY non-blind, non-`mask_sc1` data slot!
        for (bi, &blk) in active_blocks.iter().enumerate() {
            let base_p = blk << k0;
            let c = base_p / slice_sz;
            let off0 = base_p % slice_sz;
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            for t in 0..coset0 {
                let off = off0 + t;
                let is_blind = (bs..bs + ZkPolyLayout::SUBCUBE_BLIND_LEN).contains(&off);
                if !is_blind && !touched_by_sc1[bi * coset0 + t] {
                    let m_rand = tr.challenge_ext::<G>();
                    blk_weights[bi][t] += lift_g_to_p(gamma_extra * m_rand);
                }
            }
        }

        let n_rows_1b = (2 + 2 * k0) * deg_p;
        // Evaluate Round-0 sumchecks `rd = 0..k0` for a single active block `bi` with sparse `(t, val)` entries.
        let eval_block_1b = |bi: usize, entries: &[(usize, Fp)]| -> Vec<Fp> {
            let w_b = &blk_weights[bi];
            let mut f_cur = vec![P::ZERO; coset0];
            let mut cur_sum = P::ZERO;
            for &(t, val) in entries {
                let fv = P::from_fp(val);
                f_cur[t] += fv;
                cur_sum += w_b[t] * fv;
            }
            let mut out = vec![Fp::ZERO; n_rows_1b];
            out[deg_p..2 * deg_p].copy_from_slice(cur_sum.coeffs());
            let mut w_cur = w_b.clone();
            let mut cur_len = coset0;
            for rd in 0..k0 {
                let half = cur_len / 2;
                let mut g0 = P::ZERO;
                let mut g2 = P::ZERO;
                for i in 0..half {
                    let w0 = w_cur[2 * i];
                    let w1 = w_cur[2 * i + 1];
                    let w2 = two * w1 - w0;
                    let f0 = f_cur[2 * i];
                    let f1 = f_cur[2 * i + 1];
                    let f2 = two * f1 - f0;
                    g0 += w0 * f0;
                    g2 += w2 * f2;
                }
                let g1 = cur_sum - g0;
                out[(2 + 2 * rd) * deg_p..(3 + 2 * rd) * deg_p].copy_from_slice(g0.coeffs());
                out[(3 + 2 * rd) * deg_p..(4 + 2 * rd) * deg_p].copy_from_slice(g2.coeffs());
                let a = alphas_0[rd];
                let oma = P::ONE - a;
                let l0 = (a - P::ONE) * (a - two) * inv_two;
                let l1 = -a * (a - two);
                let l2 = a * (a - P::ONE) * inv_two;
                cur_sum = l0 * g0 + l1 * g1 + l2 * g2;
                for i in 0..half {
                    w_cur[i] = oma * w_cur[2 * i] + a * w_cur[2 * i + 1];
                    f_cur[i] = oma * f_cur[2 * i] + a * f_cur[2 * i + 1];
                }
                cur_len = half;
            }
            out[0..deg_p].copy_from_slice(cur_sum.coeffs());
            out
        };

        // FULL witness + mask_sc1 space: every F_p position in every active block!
        let mut full_cols: Vec<Vec<Fp>> = Vec::with_capacity(n_act * coset0);
        for bi in 0..n_act {
            for t in 0..coset0 {
                full_cols.push(eval_block_1b(bi, &[(t, Fp::ONE)]));
            }
        }
        let full_rows_1b: Vec<Vec<Fp>> = (0..n_rows_1b)
            .map(|r| full_cols.iter().map(|c| c[r]).collect())
            .collect();
        let (rank_full_1b, pivs_full_1b) = fp_row_basis(&full_rows_1b);

        // BLIND space: `n_sub` ordinary 16-Fp WHIR blind subcubes + `K_extra` (19 * deg_g zero-sum a0 splits)!
        let mut blind_cols: Vec<Vec<Fp>> =
            Vec::with_capacity(n_sub * 16 + ZkPolyLayout::SC1_A0_EXTRA_SPLITS * deg_g);
        for sub in 0..n_sub {
            let c = sel_slices[sub][0];
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            let p0 = c * slice_sz + bs;
            let bi = active_blocks.binary_search(&(p0 >> k0)).unwrap();
            let off = p0 & (coset0 - 1);
            for t in 0..16 {
                blind_cols.push(eval_block_1b(bi, &[(off + t, Fp::ONE)]));
            }
        }
        for j in 0..ZkPolyLayout::SC1_A0_EXTRA_SPLITS {
            let base_j = audit_layout.sc1_a0_split_start(j);
            for d in 0..deg_g {
                let p_head = audit_layout.slot_to_poly_idx(audit_layout.sc1_mask_start + d);
                let p_j = audit_layout.slot_to_poly_idx(base_j + d);
                let bi_h = active_blocks.binary_search(&(p_head >> k0)).unwrap();
                let bi_j = active_blocks.binary_search(&(p_j >> k0)).unwrap();
                let v = if bi_h == bi_j {
                    eval_block_1b(bi_h, &[(p_j & (coset0 - 1), Fp::ONE), (p_head & (coset0 - 1), -Fp::ONE)])
                } else {
                    let vj = eval_block_1b(bi_j, &[(p_j & (coset0 - 1), Fp::ONE)]);
                    let vh = eval_block_1b(bi_h, &[(p_head & (coset0 - 1), Fp::ONE)]);
                    (0..n_rows_1b).map(|r| vj[r] - vh[r]).collect()
                };
                blind_cols.push(v);
            }
        }
        let blind_rows_1b: Vec<Vec<Fp>> = (0..n_rows_1b)
            .map(|r| blind_cols.iter().map(|c| c[r]).collect())
            .collect();
        let (rank_blind_1b, pivs_blind_1b) = fp_row_basis(&blind_rows_1b);
        assert_eq!(
            rank_blind_1b, rank_full_1b,
            "Layer-1B K_extra HVZK LEAK for '{}' (trial {}): blind rank {} < full witness rank {}!",
            cfg.name, trial, rank_blind_1b, rank_full_1b
        );
        assert_eq!(
            pivs_blind_1b, pivs_full_1b,
            "Layer-1B K_extra row-space mismatch for '{}' (trial {})!",
            cfg.name, trial
        );
    }

    // =========================================================================
    // LAYER 2: EXACT MULTI-ROUND `P` GAUSSIAN ELIMINATION ON `f_1` (`1,024` BLIND COLS)
    // =========================================================================
    let n_f1 = 1usize << (log_w - k0);
    let mut cur_basis: Vec<Vec<(usize, P)>> = vec![Vec::new(); n_f1];
    let mut slice_f1_idx = vec![0usize; num_blind];
    let mut slice_sub = vec![0usize; num_blind];
    for c in 0..num_blind {
        let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
        let f1_idx = c * per_slice_f1 + (bs >> k0);
        slice_f1_idx[c] = f1_idx;
        slice_sub[c] = (bs % coset0) / 16;
        debug_assert!(cur_basis[f1_idx].is_empty());
        cur_basis[f1_idx].push((c, P::ONE));
    }

    let mut rows: Vec<Vec<P>> = Vec::new();

    // 2a. ALL `n_sub * q_0` quarter-folded Round-0 constraints `g_sub(y_i)`
    for qi in 0..q0 {
        let y = y0_pts[qi];
        for sub in 0..n_sub {
            let mut row = vec![P::ZERO; num_blind];
            for &c in &sub_slices[sub] {
                row[c] = P::from_fp(y.pow(slice_f1_idx[c] as u64));
            }
            rows.push(row);
        }
    }

    // 2b. `g_3(alpha_3)` PLUS upper Round-0 sumcheck rows (`rd = 4..k_0`) with exact Mixed-Field
    //     + `extra_sparse` weight propagation!
    let mut cur_sum_row = vec![P::ZERO; num_blind];
    let mut cur_weight: Vec<P> = {
        let n_mid = 1usize << (log_w - 4);
        let mut mid_w: Vec<P> = if !is_mixed {
            let scale_4: P = (0..4).fold(P::ONE, |acc, t| {
                let ut = P::from_coeffs(u_w[t].coeffs());
                acc * ((P::ONE - alphas_0[t]) + alphas_0[t] * ut)
            });
            let u_p_tail: Vec<P> = u_w[4..].iter().map(|x| P::from_coeffs(x.coeffs())).collect();
            build_pow_eq_table(&u_p_tail)
                .into_iter()
                .map(|w| scale_4 * w)
                .collect()
        } else {
            // Exact tensor-folded 4-step Mixed-Field weight:
            // `mid_w[j] = sum_{t=0..15} eq_local[t] * lift_g_to_p(pow_uw[16*j + t])`!
            let mut prefix_a = vec![P::ZERO; deg_g];
            prefix_a[0] = P::ONE;
            let mut fac = vec![P::ZERO; deg_g];
            let mut next_a = vec![P::ZERO; deg_g];
            for t in 0..4 {
                let a = alphas_0[t];
                let oma = P::ONE - a;
                let uc = u_w[t].coeffs();
                fac[0] = oma + a.scale_fp(uc[0]);
                for d in 1..deg_g {
                    fac[d] = a.scale_fp(uc[d]);
                }
                G::mul_tensor_poly(&prefix_a, &fac, &mut next_a);
                prefix_a.copy_from_slice(&next_a);
            }
            let tail_g = build_pow_eq_table(&u_w[4..]);
            let mut prod_a = vec![P::ZERO; deg_g];
            let mut tmp_g = vec![P::ZERO; deg_g];
            let mut out = Vec::with_capacity(n_mid);
            for &tg in &tail_g {
                let tc = tg.coeffs();
                for d in 0..deg_g {
                    tmp_g[d] = P::from_fp(tc[d]);
                }
                G::mul_tensor_poly(&prefix_a, &tmp_g, &mut prod_a);
                let mut acc = P::ZERO;
                for d in 0..deg_g {
                    acc += gmix_pows[d] * prod_a[d];
                }
                out.push(acc);
            }
            out
        };
        debug_assert_eq!(mid_w.len(), n_mid);
        // Inject worst-case dense SC3-Fusion `M` weights on ALL non-blind subcubes!
        let mut is_blind_sub = vec![false; n_mid];
        for c in 0..num_blind {
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            is_blind_sub[c * subcubes_per_slice + (bs / 16)] = true;
        }
        let mut m_seed = tr.challenge_ext::<G>();
        let m_step = tr.challenge_ext_nonzero::<G>();
        for m_idx in 0..n_mid {
            if !is_blind_sub[m_idx] {
                mid_w[m_idx] += lift_g_to_p(gamma_extra * m_seed);
                m_seed *= m_step;
            }
        }
        for &(p_idx, coeff) in &extra_terms {
            debug_assert!(!is_blind_sub[p_idx >> 4]);
            mid_w[p_idx >> 4] += lift_g_to_p(gamma_extra * coeff) * eq_local[p_idx & 15];
        }

        let mut mid_basis: Vec<Vec<(usize, P)>> = vec![Vec::new(); n_mid];
        let mut row_g3_alpha = vec![P::ZERO; num_blind];
        for c in 0..num_blind {
            let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
            let m_idx = c * subcubes_per_slice + (bs / 16);
            let inv_up = eq_upper[slice_sub[c]].inv();
            row_g3_alpha[c] = mid_w[m_idx] * inv_up;
            mid_basis[m_idx].push((c, inv_up));
        }
        cur_sum_row.clone_from(&row_g3_alpha);
        rows.push(row_g3_alpha);

        let mut perturbed_g2_rounds = 0usize;
        for rd in 4..k0 {
            let half = mid_basis.len() / 2;
            let mut row_g0 = vec![P::ZERO; num_blind];
            let mut row_g2 = vec![P::ZERO; num_blind];
            for i in 0..half {
                let w0 = mid_w[2 * i];
                let w1 = mid_w[2 * i + 1];
                let w2 = two * w1 - w0;
                for &(col, coef) in &mid_basis[2 * i] {
                    row_g0[col] += w0 * coef;
                    row_g2[col] -= w2 * coef;
                }
                for &(col, coef) in &mid_basis[2 * i + 1] {
                    row_g2[col] += two * w2 * coef;
                }
            }
            let a = alphas_0[rd];
            let l0 = (a - P::ONE) * (a - two) * inv_two;
            let l1 = -a * (a - two);
            let l2 = a * (a - P::ONE) * inv_two;
            let mut g2_is_perturbed = is_mixed;
            if !is_mixed {
                let u_rd = P::from_coeffs(u_w[rd].coeffs());
                let k_mul = two * u_rd - P::ONE;
                let two_inv_u = two * u_rd.inv();
                for col in 0..num_blind {
                    let g1 = cur_sum_row[col] - row_g0[col];
                    let expected_g2 = k_mul * (two_inv_u * g1 - row_g0[col]);
                    if row_g2[col] != expected_g2 {
                        g2_is_perturbed = true;
                    }
                    cur_sum_row[col] = l0 * row_g0[col] + l1 * g1 + l2 * row_g2[col];
                }
            } else {
                for col in 0..num_blind {
                    let g1 = cur_sum_row[col] - row_g0[col];
                    cur_sum_row[col] = l0 * row_g0[col] + l1 * g1 + l2 * row_g2[col];
                }
            }
            rows.push(row_g0);
            if g2_is_perturbed {
                rows.push(row_g2);
                perturbed_g2_rounds += 1;
            }

            let oma = P::ONE - a;
            let mut next_basis = Vec::with_capacity(half);
            let mut next_w = Vec::with_capacity(half);
            for i in 0..half {
                next_w.push(oma * mid_w[2 * i] + a * mid_w[2 * i + 1]);
                let mut merged = Vec::with_capacity(mid_basis[2 * i].len() + mid_basis[2 * i + 1].len());
                for &(col, coef) in &mid_basis[2 * i] {
                    merged.push((col, oma * coef));
                }
                for &(col, coef) in &mid_basis[2 * i + 1] {
                    merged.push((col, a * coef));
                }
                next_basis.push(merged);
            }
            mid_basis = next_basis;
            mid_w = next_w;
        }
        if log_w == 18 {
            assert!(
                perturbed_g2_rounds >= 1,
                "expected extra_sparse (sc3_mask_start=163_689) to perturb upper Round-0 g2 at log_w=18"
            );
        }
        debug_assert_eq!(mid_w.len(), n_f1);
        for c in 0..num_blind {
            assert_eq!(
                cur_sum_row[c],
                mid_w[slice_f1_idx[c]],
                "Round-0 -> Round-1 cur_sum_row propagation mismatch at col={}",
                c
            );
        }
        mid_w
    };

    // 2c. Trace EVERY intermediate & final round `r = 1 .. n_rounds`!
    let mut cur_vars_r = cfg.num_vars - cfg.fold_ks[0];
    let mut prev_shift_pts: Vec<P> = y0_pts.iter().map(|&y| P::from_fp(y)).collect();

    for r in 1..n_rounds {
        let k_r = cfg.fold_ks[r] as usize;
        let q_r = cfg.queries[r];
        let k_coset = 1usize << k_r;
        let (dom_base_r, cosets_r) = cfg.round_domain(r, cur_vars_r);
        let num_leaves_r = cfg.round_num_leaves(r, cur_vars_r);
        let n_cur = cur_basis.len();
        let n_next = n_cur / k_coset;
        debug_assert_eq!(cur_weight.len(), n_cur);

        let mut ood_pts = Vec::with_capacity(cfg.ood_samples);
        let mut ood_rows = Vec::with_capacity(cfg.ood_samples);
        for _ in 0..cfg.ood_samples {
            let z_ood = challenge_ood_ext::<P>(&mut tr);
            let mut row = vec![P::ZERO; num_blind];
            let mut zp = P::ONE;
            for idx in 0..n_cur {
                for &(col, coef) in &cur_basis[idx] {
                    row[col] += zp * coef;
                }
                zp *= z_ood;
            }
            ood_pts.push(z_ood);
            ood_rows.push(row.clone());
            rows.push(row);
        }

        if cfg.sks.is_some() {
            // Independent affine shift-combiner scalars matching `whir_prove_chained_mixed`!
            for (&pt, ood_row) in ood_pts.iter().zip(ood_rows.iter()) {
                let g_i = tr.challenge_ext::<P>();
                add_univariate_weight(&mut cur_weight, pt, g_i);
                for col in 0..num_blind {
                    cur_sum_row[col] += g_i * ood_row[col];
                }
            }
            for &pt in &prev_shift_pts {
                let g_i = tr.challenge_ext::<P>();
                add_univariate_weight(&mut cur_weight, pt, g_i);
                let mut zp = P::ONE;
                for idx in 0..n_cur {
                    let w_pt = g_i * zp;
                    for &(col, coef) in &cur_basis[idx] {
                        cur_sum_row[col] += w_pt * coef;
                    }
                    zp *= pt;
                }
            }
        } else {
            let gamma_r = tr.challenge_ext::<P>();
            let mut g_pow = gamma_r;
            for (&pt, ood_row) in ood_pts.iter().zip(ood_rows.iter()) {
                add_univariate_weight(&mut cur_weight, pt, g_pow);
                for col in 0..num_blind {
                    cur_sum_row[col] += g_pow * ood_row[col];
                }
                g_pow *= gamma_r;
            }
            for &pt in &prev_shift_pts {
                add_univariate_weight(&mut cur_weight, pt, g_pow);
                let mut zp = P::ONE;
                for idx in 0..n_cur {
                    let w_pt = g_pow * zp;
                    for &(col, coef) in &cur_basis[idx] {
                        cur_sum_row[col] += w_pt * coef;
                    }
                    zp *= pt;
                }
                g_pow *= gamma_r;
            }
        }

        let mut yr_leaves = Vec::with_capacity(q_r);
        while yr_leaves.len() < q_r {
            let leaf_idx = tr.challenge_indices_mod(1, num_leaves_r)[0];
            if !yr_leaves.contains(&leaf_idx) {
                yr_leaves.push(leaf_idx);
            }
        }
        let coset_rows_per_query = if r + 1 < n_rounds {
            k_coset
        } else {
            k_coset - 1
        };
        let mut next_shift_pts = Vec::with_capacity(q_r);
        for &leaf_idx in &yr_leaves {
            let y = whir_folded_query_point_multi(leaf_idx, dom_base_r, cosets_r, cfg.fold_ks[r]);
            next_shift_pts.push(P::from_fp(y));
            let mut y_pows = Vec::with_capacity(n_next);
            let mut cur = Fp::ONE;
            for _ in 0..n_next {
                y_pows.push(cur);
                cur *= y;
            }
            for u in 0..coset_rows_per_query {
                let mut row = vec![P::ZERO; num_blind];
                for j in 0..n_next {
                    let yp = y_pows[j];
                    for &(col, coef) in &cur_basis[k_coset * j + u] {
                        row[col] += coef.scale_fp(yp);
                    }
                }
                rows.push(row);
            }
        }

        let alphas_r: Vec<P> = (0..k_r).map(|_| tr.challenge_ext::<P>()).collect();
        for t in 0..k_r {
            let half = cur_basis.len() / 2;
            let mut row_g0 = vec![P::ZERO; num_blind];
            let mut row_g2 = vec![P::ZERO; num_blind];
            for i in 0..half {
                let w0 = cur_weight[2 * i];
                let w1 = cur_weight[2 * i + 1];
                let w2 = two * w1 - w0;
                for &(col, coef) in &cur_basis[2 * i] {
                    row_g0[col] += w0 * coef;
                    row_g2[col] -= w2 * coef;
                }
                for &(col, coef) in &cur_basis[2 * i + 1] {
                    row_g2[col] += two * w2 * coef;
                }
            }
            let a = alphas_r[t];
            let l0 = (a - P::ONE) * (a - two) * inv_two;
            let l1 = -a * (a - two);
            let l2 = a * (a - P::ONE) * inv_two;
            for col in 0..num_blind {
                let g1 = cur_sum_row[col] - row_g0[col];
                cur_sum_row[col] = l0 * row_g0[col] + l1 * g1 + l2 * row_g2[col];
            }
            let is_very_last_sc = (r + 1 == n_rounds) && (t + 1 == k_r);
            rows.push(row_g0);
            if !is_very_last_sc {
                rows.push(row_g2);
            }

            let oma = P::ONE - a;
            let mut next_basis = Vec::with_capacity(half);
            let mut next_w = Vec::with_capacity(half);
            for i in 0..half {
                next_w.push(oma * cur_weight[2 * i] + a * cur_weight[2 * i + 1]);
                let mut merged = Vec::with_capacity(cur_basis[2 * i].len() + cur_basis[2 * i + 1].len());
                for &(col, coef) in &cur_basis[2 * i] {
                    merged.push((col, oma * coef));
                }
                for &(col, coef) in &cur_basis[2 * i + 1] {
                    merged.push((col, a * coef));
                }
                next_basis.push(merged);
            }
            cur_basis = next_basis;
            cur_weight = next_w;
        }
        prev_shift_pts = next_shift_pts;
        cur_vars_r -= cfg.fold_ks[r];
    }

    // 2d. All `2^{final_vars}` `FinalPoly` coefficients sent in the clear!
    let mut final_ip_row = vec![P::ZERO; num_blind];
    for (idx, basis_entry) in cur_basis.iter().enumerate() {
        let mut row = vec![P::ZERO; num_blind];
        let wf = cur_weight[idx];
        for &(col, coef) in basis_entry {
            row[col] += coef;
            final_ip_row[col] += wf * coef;
        }
        rows.push(row);
    }
    assert_eq!(
        final_ip_row, cur_sum_row,
        "exact WHIR final sumcheck inner-product identity <w_final, FinalPoly> == cur_sum_row failed!"
    );

    let total_rows = rows.len();
    assert!(
        total_rows <= num_blind,
        "Layer-2 F_{{p^{}}} audit FAILED for '{}' (trial {}): {} rows > {} blind cols!",
        deg_p, cfg.name, trial, total_rows, num_blind
    );

    let mut rank = 0usize;
    for col in 0..num_blind {
        if rank == total_rows {
            break;
        }
        let Some(piv_rel) = rows[rank..].iter().position(|r| r[col] != P::ZERO) else {
            continue;
        };
        let piv = rank + piv_rel;
        rows.swap(rank, piv);
        let inv_p = rows[rank][col].inv();
        for c in col..num_blind {
            rows[rank][c] *= inv_p;
        }
        let (top, bot) = rows.split_at_mut(rank + 1);
        let piv_row = &top[rank];
        for r in bot.iter_mut() {
            let f = r[col];
            if f != P::ZERO {
                for c in col..num_blind {
                    r[c] -= f * piv_row[c];
                }
            }
        }
        rank += 1;
    }

    assert_eq!(
        rank, total_rows,
        "Layer-2 F_{{p^{}}} joint-rank audit FAILED for '{}' (trial {}, fold_ks={:?}, queries={:?}, final_vars={}): rank {} < {} rows (out of {} blind cols)!",
        deg_p, cfg.name, trial, cfg.fold_ks, cfg.queries, cfg.num_vars - cfg.fold_ks.iter().sum::<u32>(), rank, total_rows, num_blind
    );
    (layer1_rank, rank, num_blind)
}

/// Exact linear-algebraic **FULL MULTI-ROUND & MULTI-TRIAL** Zero-Knowledge Joint-Rank Verification
/// (automatically dispatches across `Fp5+Fp5`, `Fp5+Fp6`, and `Fp6+Fp7`!)!
pub fn verify_whir_zk_joint_rank(cfg: &WhirConfig) -> (usize, usize) {
    assert!(cfg.num_vars >= 17, "multi-round joint-rank verifier requires log_w >= 17 subcube layout");
    let n_rounds = cfg.fold_ks.len();
    assert!(n_rounds >= 2, "expected at least 2 WHIR rounds");
    let k0 = cfg.fold_ks[0] as usize;
    let max_k0 = if cfg.num_vars == 17 { 7 } else { 8 };
    assert!(
        (4..=max_k0).contains(&k0),
        "expected k_0 ∈ 4..={} so every 16-Fp subcube sits inside one Round-0 fold block",
        max_k0
    );

    let coset0 = 1usize << k0;
    let mut residue_counts = vec![0usize; coset0];
    for c in 0..ZkPolyLayout::SUBCUBE_SLICES {
        let bs = ZkPolyLayout::subcube_blind_start(cfg.num_vars, c);
        for off in 0..ZkPolyLayout::SUBCUBE_BLIND_LEN {
            residue_counts[(bs + off) % coset0] += 1;
        }
    }
    let expected_per_res = (ZkPolyLayout::SUBCUBE_SLICES * ZkPolyLayout::SUBCUBE_BLIND_LEN) / coset0;
    for (u, &cnt) in residue_counts.iter().enumerate() {
        assert_eq!(cnt, expected_per_res, "Round-0 residue {} uneven blind count", u);
    }

    let deg_g = cfg.ext_gkr_deg();
    let deg_p = cfg.ext_pcs_deg();
    let results: Vec<(usize, usize, usize)> = thread::scope(|s| {
        let handles: Vec<_> = (0..ZK_JOINT_RANK_TRIALS)
            .map(|trial| {
                s.spawn(move || match (deg_g, deg_p) {
                    (5, 5) => verify_whir_zk_joint_rank_single_trial::<Fp5, Fp5>(cfg, trial),
                    (5, 6) => verify_whir_zk_joint_rank_single_trial::<Fp5, Fp6>(cfg, trial),
                    (6, 7) => verify_whir_zk_joint_rank_single_trial::<Fp6, Fp7>(cfg, trial),
                    _ => panic!("unsupported extension pair (Fp{}, Fp{})", deg_g, deg_p),
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let (_l1_rank, l2_rank, num_blind) = results[0];
    (l2_rank, num_blind)
}

/// Self-test: builds a real Sparse-Base4 XOR/Maj/Ch + R1CS circuit, proves & verifies
/// via Zero-Knowledge Gruen/CFS17 Spartan-WHIR + 4-ary LogUp-GKR, confirms randomized ZK non-determinism
/// (two proofs of identical witness have different roots/bytes), and confirms adversarial forgery rejection!
pub fn run_spartan_logup_selftest(hw_sha256_mhps: f64) -> SpartanWhirStats {
    use crate::r1cs::LinearComb;

    let mut cs = ConstraintSystem::new();
    let (id_sp8, id_unpack4) = cs.register_sha_sparse4_tables();

    let sp4 = |x: u32| -> u32 {
        (x & 1) + 4 * ((x >> 1) & 1) + 16 * ((x >> 2) & 1) + 64 * ((x >> 3) & 1)
    };

    let a_val = 0xD7u32;
    let b_val = 0x6Bu32;
    let c_val = 0xA4u32;
    let expected_xor = a_val ^ b_val ^ c_val;
    let expected_maj = (a_val & b_val) ^ (a_val & c_val) ^ (b_val & c_val);

    let pub_xor = cs.alloc_public(Fp::new(expected_xor));
    let pub_maj = cs.alloc_public(Fp::new(expected_maj));

    let alloc_byte_sp4 = |cs: &mut ConstraintSystem, val: u32| {
        let v = cs.alloc_witness(Fp::new(val));
        let slo = cs.alloc_witness(Fp::new(sp4(val & 0xF)));
        let shi = cs.alloc_witness(Fp::new(sp4(val >> 4)));
        cs.add_lookup(
            id_sp8,
            vec![LinearComb::var(v), LinearComb::var(slo), LinearComb::var(shi)],
        );
        (v, slo, shi)
    };
    let (_, a_lo, a_hi) = alloc_byte_sp4(&mut cs, a_val);
    let (_, b_lo, b_hi) = alloc_byte_sp4(&mut cs, b_val);
    let (_, c_lo, c_hi) = alloc_byte_sp4(&mut cs, c_val);

    let mut s_lo_lc = LinearComb::var(a_lo);
    s_lo_lc.add_term(b_lo, Fp::ONE);
    s_lo_lc.add_term(c_lo, Fp::ONE);
    let x_lo = cs.alloc_witness(Fp::new(expected_xor & 0xF));
    let m_lo = cs.alloc_witness(Fp::new(expected_maj & 0xF));
    cs.add_lookup(id_unpack4, vec![s_lo_lc, LinearComb::var(x_lo), LinearComb::var(m_lo)]);

    let mut s_hi_lc = LinearComb::var(a_hi);
    s_hi_lc.add_term(b_hi, Fp::ONE);
    s_hi_lc.add_term(c_hi, Fp::ONE);
    let x_hi = cs.alloc_witness(Fp::new(expected_xor >> 4));
    let m_hi = cs.alloc_witness(Fp::new(expected_maj >> 4));
    cs.add_lookup(id_unpack4, vec![s_hi_lc, LinearComb::var(x_hi), LinearComb::var(m_hi)]);

    let mut xor_byte = LinearComb::var(x_lo);
    xor_byte.add_term(x_hi, Fp::new(16));
    cs.enforce_eq(xor_byte, LinearComb::var(pub_xor));

    let mut maj_byte = LinearComb::var(m_lo);
    maj_byte.add_term(m_hi, Fp::new(16));
    cs.enforce_eq(maj_byte, LinearComb::var(pub_maj));

    let log_w = zk_required_log_w(&cs);
    let (cfg, _) = auto_whir_single_config(
        "selftest-zk-gkr",
        log_w,
        Regime::JohnsonBound,
        SecurityModel::QuantumQROM,
        100,
        32,
        hw_sha256_mhps,
        600.0,
        Some(12),
    );

    let journal = [0x42u8; 72];
    let (proof, mut stats) = spartan_whir_prove(&cs, &journal, &cfg);
    let (proof2, _) = spartan_whir_prove(&cs, &journal, &cfg);
    assert_ne!(proof, proof2, "ZK prover MUST produce randomized, non-deterministic proofs!");
    assert_ne!(
        &proof[0..cfg.digest_bytes],
        &proof2[0..cfg.digest_bytes],
        "ZK polynomial commitment root MUST be randomized by OS entropy!"
    );

    let t_v = Instant::now();
    spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj)], &cfg, &proof)
        .expect("honest ZK Spartan-WHIR+LogUp-GKR proof MUST verify!");
    stats.verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
    spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj)], &cfg, &proof2)
        .expect("second independent ZK proof MUST also verify!");

    // Adversarial test 1: wrong public XOR output MUST fail!
    assert!(
        spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor ^ 1), Fp::new(expected_maj)], &cfg, &proof).is_err(),
        "must reject wrong public XOR!"
    );
    // Adversarial test 2: wrong public Maj output MUST fail!
    assert!(
        spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj ^ 1)], &cfg, &proof).is_err(),
        "must reject wrong public Maj!"
    );
    // Adversarial test 3: flipped GKR/sumcheck byte MUST fail!
    let mut bad_p = proof.clone();
    bad_p[70] ^= 0x01;
    assert!(
        spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj)], &cfg, &bad_p).is_err(),
        "must reject tampered ZK Spartan-WHIR LogUp-GKR proof!"
    );

    stats
}
