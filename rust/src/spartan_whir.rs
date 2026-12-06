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

use crate::koala::{pack_fp5_slice, unpack_fp5_slice, Fp, Fp5};
use crate::r1cs::ConstraintSystem;
use crate::rng::{zeroize_fp, zeroize_fp5, ZkRng};
use crate::transcript::Transcript;
use crate::whir_opt::{optimize_whir_exact_wire, Regime, SecurityModel, WhirCandidate};
use crate::whir_pcs::{whir_commit, whir_prove_chained, whir_verify_chained, WhirConfig};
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
    pub slice_sz: usize,
    pub blind_per_slice: usize,
    pub data_per_slice: usize,
    pub num_priv: usize,
    pub t_len: usize,
    pub logup_blind_start: usize,
    pub sc1_mask_start: usize,
    pub log_c: usize,
    pub gkr_mask_starts: Vec<(usize, usize, usize)>, // (start_data_slot, m_layer, deg_layer)
    pub sc3_mask_start: usize,
    pub total_blind_slots: usize,
}

impl ZkPolyLayout {
    pub const SUBCUBE_SLICES: usize = 1024;
    pub const SUBCUBE_BLIND_LEN: usize = 16;

    pub fn compute(cs: &ConstraintSystem) -> Self {
        let num_priv = cs.z.len() - 1 - cs.num_pub;
        let t_len = cs.total_table_rows();
        let l_len = cs.lookups.len();
        let log_c = cs.constraints.len().next_power_of_two().max(2).trailing_zeros() as usize;
        let n_bot = logup_gkr_n_bot(l_len, t_len);
        let m_bot = n_bot.trailing_zeros() as usize;
        let m_top = logup_gkr_m_top(m_bot);

        let logup_blind_start = num_priv + t_len;
        let sc1_mask_start = logup_blind_start + LOGUP_BLIND_PAIRS * 2;
        let mut cursor = sc1_mask_start + 5 * (1 + log_c * SC1_DEG);

        let mut gkr_mask_starts = Vec::new();
        let mut m_cur = m_top;
        while m_cur < m_bot {
            gkr_mask_starts.push((cursor, m_cur, LOGUP_UP_DEG));
            cursor += 5 * (1 + m_cur * LOGUP_UP_DEG);
            m_cur += 2;
        }
        gkr_mask_starts.push((cursor, m_bot, LOGUP_BOT_DEG));
        cursor += 5 * (1 + m_bot * LOGUP_BOT_DEG);

        let sc3_mask_start = cursor;
        let mut log_w = 12u32;
        loop {
            let n_w = 1usize << log_w;
            let (num_slices, slice_sz, blind_per_slice) = if log_w >= 19 {
                (Self::SUBCUBE_SLICES, n_w / Self::SUBCUBE_SLICES, Self::SUBCUBE_BLIND_LEN)
            } else {
                let ns = (n_w / 32).min(256);
                let ssz = n_w / ns;
                (ns, ssz, ssz / 2)
            };
            let data_per_slice = slice_sz - blind_per_slice;
            let total_data_slots = sc3_mask_start + 5 * (1 + (log_w as usize) * 2);
            if total_data_slots <= num_slices * data_per_slice {
                return Self {
                    log_w,
                    n_w,
                    slice_sz,
                    blind_per_slice,
                    data_per_slice,
                    num_priv,
                    t_len,
                    logup_blind_start,
                    sc1_mask_start,
                    log_c,
                    gkr_mask_starts,
                    sc3_mask_start,
                    total_blind_slots: n_w - total_data_slots,
                };
            }
            log_w += 1;
        }
    }

    /// Exact offset within `slice_sz` where the `blind_per_slice` consecutive pure OS-CSPRNG `Fp`
    /// randoms begin for slice `c ∈ 0..num_slices`.
    /// For `log_w >= 19` (`slice_sz >= 512`, `1,024` slices, `16` blinds/slice):
    ///   `s = c & 3`, `j = c >> 2`
    ///   `b(c) = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7`  (breaks mod-32 coset orbits!)
    ///   `q(c) = ((c >> 5) + s) & 3`                            (selects 16-slot subcube `0..4`)
    ///   `offset = b(c) * 64 + q(c) * 16`
    #[inline]
    pub fn subcube_blind_start_19(c: usize) -> usize {
        let s = c & 3;
        let j = c >> 2;
        let b = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7;
        let q = ((c >> 5) + s) & 3;
        b * 64 + q * 16
    }

    #[inline]
    pub fn blind_start_in_slice(&self, c: usize) -> usize {
        if self.log_w >= 19 {
            Self::subcube_blind_start_19(c)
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

/// Public helper returning the exact `log_w` required for ZK-blinded `poly_w`.
pub fn zk_required_log_w(cs: &ConstraintSystem) -> u32 {
    ZkPolyLayout::compute(cs).log_w
}

/// Chiesa–Forbes–Spooner (CFS17) separable zero-knowledge sumcheck masking polynomial:
/// `R(X_0, ..., X_{m-1}) = a_0 + sum_{i=0}^{m-1} sum_{j=1}^{deg} c_{i, j} * X_i^j`.
struct CfsMask {
    m: usize,
    deg: usize,
    a0: Fp5,
    coeffs: Vec<Fp5>, // length `m * deg`
}

impl Drop for CfsMask {
    fn drop(&mut self) {
        zeroize_fp5(std::slice::from_mut(&mut self.a0));
        zeroize_fp5(&mut self.coeffs);
    }
}

impl CfsMask {
    fn sample(m: usize, deg: usize, rng: &mut ZkRng) -> Self {
        let a0 = rng.next_fp5();
        let mut coeffs = Vec::with_capacity(m * deg);
        for _ in 0..(m * deg) {
            coeffs.push(rng.next_fp5());
        }
        Self { m, deg, a0, coeffs }
    }

    fn write_to_poly(&self, poly_w: &mut [Fp], layout: &ZkPolyLayout, start_slot: usize) {
        let mut s = start_slot;
        for &c in &self.a0.0 {
            poly_w[layout.slot_to_poly_idx(s)] = c;
            s += 1;
        }
        for elem in &self.coeffs {
            for &c in &elem.0 {
                poly_w[layout.slot_to_poly_idx(s)] = c;
                s += 1;
            }
        }
    }

    /// Exact sum over `{0, 1}^m`: `2^m * a_0 + 2^(m-1) * sum_{i,j} c_{i,j}`.
    fn hypercube_sum(&self) -> Fp5 {
        let pow_m = Fp::TWO.pow(self.m as u64);
        let pow_m1 = Fp::TWO.pow((self.m - 1) as u64);
        let mut c_sum = Fp5::ZERO;
        for &c in &self.coeffs {
            c_sum += c;
        }
        self.a0.scale_fp(pow_m) + c_sum.scale_fp(pow_m1)
    }

    /// Exact `eq(tau, x)`-weighted sum over `{0, 1}^m` for Gruen's `eq`-factored CFS17 sumcheck:
    /// `sum_{x ∈ {0,1}^m} eq(tau, x) * R(x) = a_0 + sum_{i=0}^{m-1} (sum_{j=1}^{deg} c_{i,j}) * tau_i`
    /// (since `x_i^j = x_i` on `{0, 1}` and `sum_{x_{-i}} eq(tau_{-i}, x_{-i}) = 1`!).
    fn eq_weighted_sum(&self, tau: &[Fp5]) -> Fp5 {
        debug_assert_eq!(tau.len(), self.m);
        let mut acc = self.a0;
        for i in 0..self.m {
            let mut c_i = Fp5::ZERO;
            for j in 0..self.deg {
                c_i += self.coeffs[i * self.deg + j];
            }
            acc += c_i * tau[i];
        }
        acc
    }

    /// Exact `eq`-factored univariate round polynomial evaluations `[r_k(0), r_k(1), ..., r_k(deg)]`
    /// for Gruen's `eq`-factored CFS17 sumcheck at round `round_k`:
    /// `r_k(X) = a_0 + sum_{i < k} sum_j c_{i,j} r_i^j + sum_{i > k} (sum_j c_{i,j}) tau_i + sum_j c_{k,j} X^j`.
    fn round_evals_eq_factored(&self, round_k: usize, bound_r: &[Fp5], tau: &[Fp5]) -> Vec<Fp5> {
        let mut base = self.a0;
        for i in 0..round_k {
            let mut rp = bound_r[i];
            for j in 0..self.deg {
                base += self.coeffs[i * self.deg + j] * rp;
                rp *= bound_r[i];
            }
        }
        for i in (round_k + 1)..self.m {
            let mut c_i = Fp5::ZERO;
            for j in 0..self.deg {
                c_i += self.coeffs[i * self.deg + j];
            }
            base += c_i * tau[i];
        }
        let mut out = Vec::with_capacity(self.deg + 1);
        for t in 0..=self.deg {
            let tf = Fp::new(t as u32);
            let mut tp = tf;
            let mut var_part = Fp5::ZERO;
            for j in 0..self.deg {
                var_part += self.coeffs[round_k * self.deg + j].scale_fp(tp);
                tp *= tf;
            }
            out.push(base + var_part);
        }
        out
    }

    /// Exact evaluation `R(r_0, ..., r_{m-1})`.
    fn eval_at(&self, r: &[Fp5]) -> Fp5 {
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

    /// Exact univariate round polynomial evaluations `[r_k(0), r_k(1), ..., r_k(deg)]` for round `k`.
    fn round_evals(&self, round_k: usize, bound_r: &[Fp5]) -> Vec<Fp5> {
        let rem = self.m - 1 - round_k;
        let scale_rem = Fp::TWO.pow(rem as u64);
        let mut pref = self.a0;
        for i in 0..round_k {
            let mut rp = bound_r[i];
            for j in 0..self.deg {
                pref += self.coeffs[i * self.deg + j] * rp;
                rp *= bound_r[i];
            }
        }
        let suff = if rem == 0 {
            Fp5::ZERO
        } else {
            let mut s = Fp5::ZERO;
            for i in (round_k + 1)..self.m {
                for j in 0..self.deg {
                    s += self.coeffs[i * self.deg + j];
                }
            }
            s.scale_fp(Fp::TWO.pow((rem - 1) as u64))
        };
        let base = pref.scale_fp(scale_rem) + suff;
        let mut out = Vec::with_capacity(self.deg + 1);
        for t in 0..=self.deg {
            let tf = Fp::new(t as u32);
            let mut tp = tf;
            let mut var_part = Fp5::ZERO;
            for j in 0..self.deg {
                var_part += self.coeffs[round_k * self.deg + j].scale_fp(tp);
                tp *= tf;
            }
            out.push(base + var_part.scale_fp(scale_rem));
        }
        out
    }
}

/// Fold `lam_sum * S_R + lam_eval * R(r)` into a dense `m_priv` vector (or accumulate `m_at_rw` / sparse terms).
/// When `eq_tau` is `Some(tau)`, uses Gruen's `eq(tau, x)`-weighted sum `a_0 + sum_i (sum_j c_{i,j}) * tau_i`;
/// when `eq_tau` is `None`, uses plain hypercube sum `2^m * a_0 + 2^(m-1) * sum_{i,j} c_{i,j}`.
fn cfs_mask_linear_terms(
    layout: &ZkPolyLayout,
    start_slot: usize,
    m: usize,
    deg: usize,
    eq_tau: Option<&[Fp5]>,
    r: &[Fp5],
    lam_sum: Fp5,
    lam_eval: Fp5,
) -> Vec<(usize, Fp5)> {
    let x1 = Fp5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    let x2 = Fp5([Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]);
    let x3 = Fp5([Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO]);
    let x4 = Fp5([Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE]);
    let basis = [Fp5::ONE, x1, x2, x3, x4];

    let mut out = Vec::with_capacity(5 * (1 + m * deg));
    let mut push_fp5 = |slot_base: usize, w: Fp5| {
        for b in 0..5 {
            out.push((layout.slot_to_poly_idx(slot_base + b), w * basis[b]));
        }
    };

    match eq_tau {
        Some(tau) => {
            debug_assert_eq!(tau.len(), m);
            push_fp5(start_slot, lam_sum + lam_eval);
            let mut slot = start_slot + 5;
            for i in 0..m {
                let sum_part = lam_sum * tau[i];
                let mut rp = r[i];
                for _j in 0..deg {
                    push_fp5(slot, sum_part + lam_eval * rp);
                    slot += 5;
                    rp *= r[i];
                }
            }
        }
        None => {
            let pow_m = Fp::TWO.pow(m as u64);
            let pow_m1 = Fp::TWO.pow((m - 1) as u64);
            push_fp5(start_slot, lam_sum.scale_fp(pow_m) + lam_eval);
            let mut slot = start_slot + 5;
            let sum_part = lam_sum.scale_fp(pow_m1);
            for i in 0..m {
                let mut rp = r[i];
                for _j in 0..deg {
                    push_fp5(slot, sum_part + lam_eval * rp);
                    slot += 5;
                    rp *= r[i];
                }
            }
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

fn build_eq_table_serial(r: &[Fp5]) -> Vec<Fp5> {
    let m = r.len();
    let mut eq = Vec::with_capacity(1usize << m);
    eq.push(Fp5::ONE);
    for &ri in r {
        let one_m_r = Fp5::ONE - ri;
        let cur_len = eq.len();
        for i in 0..cur_len {
            let v = eq[i];
            eq[i] = v * one_m_r;
            eq.push(v * ri);
        }
    }
    eq
}

fn build_eq_table(r: &[Fp5]) -> Vec<Fp5> {
    let m = r.len();
    if m < 12 {
        return build_eq_table_serial(r);
    }
    let split = m / 2;
    let eq_lo = build_eq_table_serial(&r[..split]);
    let eq_hi = build_eq_table_serial(&r[split..]);
    let lo_len = eq_lo.len();
    let mut out = vec![Fp5::ZERO; 1usize << m];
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
/// Total size `1 + 2 + ... + 2^(m-1) = 2^m - 1` (LESS than a single full `eq(tau)` table, ZERO folding!).
fn build_eq_suffix_tables(tau: &[Fp5]) -> Vec<Vec<Fp5>> {
    let m = tau.len();
    let mut out: Vec<Vec<Fp5>> = vec![Vec::new(); m];
    if m == 0 {
        return out;
    }
    out[m - 1] = vec![Fp5::ONE];
    let nt = num_threads();
    for k in (0..m - 1).rev() {
        let prev = &out[k + 1];
        let tk = tau[k + 1];
        let omt = Fp5::ONE - tk;
        let n_prev = prev.len();
        let mut next = vec![Fp5::ZERO; n_prev * 2];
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

fn mle_point_to_whir_pow_point(r: &[Fp5]) -> (Fp5, Vec<Fp5>) {
    let mut scale = Fp5::ONE;
    let mut u = Vec::with_capacity(r.len());
    for &ri in r {
        let omr = Fp5::ONE - ri;
        scale *= omr;
        u.push(ri * omr.inv());
    }
    (scale, u)
}

#[inline]
fn eval_deg2_012(g0: Fp5, g1: Fp5, g2: Fp5, alpha: Fp5) -> Fp5 {
    let one = Fp5::ONE;
    let two = Fp5::from_fp(Fp::TWO);
    let inv2 = Fp::INV_TWO;
    let a1 = alpha - one;
    let a2 = alpha - two;
    g0 * (a1 * a2).scale_fp(inv2) - g1 * (alpha * a2) + g2 * (alpha * a1).scale_fp(inv2)
}

#[inline]
fn eval_deg_n<const N: usize>(g: &[Fp5; N], alpha: Fp5) -> Fp5 {
    let mut diff = [Fp5::ZERO; N];
    for i in 0..N {
        diff[i] = alpha - Fp5::from_fp(Fp::new(i as u32));
    }
    let mut pref = [Fp5::ONE; N];
    for i in 1..N {
        pref[i] = pref[i - 1] * diff[i - 1];
    }
    let mut suff = [Fp5::ONE; N];
    for i in (0..N - 1).rev() {
        suff[i] = suff[i + 1] * diff[i + 1];
    }
    let mut fact = [Fp::ONE; N];
    for i in 1..N {
        fact[i] = fact[i - 1] * Fp::new(i as u32);
    }
    let mut acc = Fp5::ZERO;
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
fn eval_frac_gate<const K: usize>(p: &[Fp5; K], q: &[Fp5; K]) -> (Fp5, Fp5) {
    let mut pref = [Fp5::ONE; K];
    for k in 1..K {
        pref[k] = pref[k - 1] * q[k - 1];
    }
    let prod_q = pref[K - 1] * q[K - 1];
    let mut suff = Fp5::ONE;
    let mut sum_p = Fp5::ZERO;
    for k in (0..K).rev() {
        sum_p += p[k] * (pref[k] * suff);
        suff *= q[k];
    }
    (sum_p, prod_q)
}

fn fold_fp5_vec(v: &[Fp5], r: Fp5) -> Vec<Fp5> {
    let half = v.len() / 2;
    let omr = Fp5::ONE - r;
    if half < 8192 {
        let mut out = Vec::with_capacity(half);
        for j in 0..half {
            out.push(omr * v[2 * j] + r * v[2 * j + 1]);
        }
        return out;
    }
    let mut out = vec![Fp5::ZERO; half];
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

fn fold_fp_to_fp5_vec(v: &[Fp], r: Fp5) -> Vec<Fp5> {
    let half = v.len() / 2;
    let omr = Fp5::ONE - r;
    if half < 8192 {
        let mut out = Vec::with_capacity(half);
        for j in 0..half {
            out.push(omr.scale_fp(v[2 * j]) + r.scale_fp(v[2 * j + 1]));
        }
        return out;
    }
    let mut out = vec![Fp5::ZERO; half];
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

/// 18-core **Gruen `eq`-Factored** CFS17 Zero-Knowledge Degree-2 Sumcheck Prover (`ePrint 2024/108` + `2024/1046`):
/// `sum_x eq(tau, x) * (A(x)*B(x) - C(x) + rho * R_mask(x)) = rho * S_R(tau)`!
/// - Factors out linear `eq(tau_i, X)` every round -> sends only **2 `Fp5`s/round `(h0, h2)`** instead of 3!
/// - Runs Round 0 directly in **base field `Fp`** (`az_fp * bz_fp - cz_fp`) before folding to `Fp5`!
fn prove_r1cs_zerocheck_zk(
    tau: &[Fp5],
    az_fp: Vec<Fp>,
    bz_fp: Vec<Fp>,
    cz_fp: Vec<Fp>,
    mask: &CfsMask,
    rho: Fp5,
    s_mask: Fp5,
    tr: &mut Transcript,
) -> (Vec<Fp5>, Vec<Fp5>, Fp5, Fp5, Fp5, Fp5) {
    let m = tau.len();
    debug_assert_eq!(az_fp.len(), 1usize << m);
    let eq_suf = build_eq_suffix_tables(tau);
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * SC1_DEG);
    let mut cur_sum = rho * s_mask;
    let nt = num_threads();

    // Round 0 directly in base field `Fp` (`ePrint 2024/1046` small-field optimization)!
    let half0 = az_fp.len() / 2;
    let eq0 = &eq_suf[0];
    let (mut h0, mut h2) = if half0 < 4096 {
        let (mut h0, mut h2) = (Fp5::ZERO, Fp5::ZERO);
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
                        let (mut h0, mut h2) = (Fp5::ZERO, Fp5::ZERO);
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
            let mut tot = (Fp5::ZERO, Fp5::ZERO);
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
    let h1 = (cur_sum - (Fp5::ONE - tau[0]) * h0) * tau[0].inv();

    flat_polys.push(h0);
    flat_polys.push(h2);
    tr.absorb_fp5(0x40, h0);
    tr.absorb_fp5(0x41, h2);
    let r0 = tr.challenge_fp5();
    challenges.push(r0);
    cur_sum = eval_deg2_012(h0, h1, h2, r0);

    let mut az = fold_fp_to_fp5_vec(&az_fp, r0);
    let mut bz = fold_fp_to_fp5_vec(&bz_fp, r0);
    let mut cz = fold_fp_to_fp5_vec(&cz_fp, r0);

    for round_k in 1..m {
        let half = az.len() / 2;
        let eq_s = &eq_suf[round_k];
        let (mut h0, mut h2) = if half < 4096 {
            let (mut h0, mut h2) = (Fp5::ZERO, Fp5::ZERO);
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
                            let (mut h0, mut h2) = (Fp5::ZERO, Fp5::ZERO);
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
                let mut tot = (Fp5::ZERO, Fp5::ZERO);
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
        let h1 = (cur_sum - (Fp5::ONE - tk) * h0) * tk.inv();

        flat_polys.push(h0);
        flat_polys.push(h2);
        tr.absorb_fp5(0x40, h0);
        tr.absorb_fp5(0x41, h2);
        let r = tr.challenge_fp5();
        challenges.push(r);
        cur_sum = eval_deg2_012(h0, h1, h2, r);

        az = fold_fp5_vec(&az, r);
        bz = fold_fp5_vec(&bz, r);
        cz = fold_fp5_vec(&cz, r);
    }

    let v_mask = mask.eval_at(&challenges);
    debug_assert_eq!(az[0] * bz[0] - cz[0] + rho * v_mask, cur_sum);
    (challenges, flat_polys, az[0], bz[0], cz[0], v_mask)
}

/// 18-core **Gruen `eq`-Factored** CFS17 Zero-Knowledge `K`-ary LogUp-GKR Layer Sumcheck (`DEG = K`, `N_PTS = K + 1`)!
/// Factors out linear `eq(tau_k, X)` every round -> skips BOTH `t = 1` and `t = K + 1` (~30% faster + saves 1 `Fp5`/round)!
fn prove_frac_gkr_layer_zk<const K: usize, const DEG: usize, const N_PTS: usize>(
    tau: &[Fp5],
    mut p: [Vec<Fp5>; K],
    mut q: [Vec<Fp5>; K],
    lam: Fp5,
    raw_target: Fp5,
    mask: &CfsMask,
    rho: Fp5,
    s_mask: Fp5,
    tr: &mut Transcript,
) -> (Vec<Fp5>, Vec<Fp5>, [Fp5; K], [Fp5; K], Fp5) {
    debug_assert_eq!(DEG, K);
    debug_assert_eq!(N_PTS, DEG + 1);
    let m = tau.len();
    let eq_suf = build_eq_suffix_tables(tau);
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * DEG);
    let mut cur_sum = raw_target + rho * s_mask;
    let nt = num_threads();

    // Evaluate ONLY `t = 0` and `t = 2..N_PTS` (skipping `t = 1`, which is recovered via Gruen's relation)!
    let eval_range = |lo: usize, hi: usize, eq_s: &[Fp5], p_r: &[Vec<Fp5>; K], q_r: &[Vec<Fp5>; K]| -> [Fp5; N_PTS] {
        let mut h = [Fp5::ZERO; N_PTS];
        for j in lo..hi {
            let e = eq_s[j];
            let mut pt = [Fp5::ZERO; K];
            let mut dp = [Fp5::ZERO; K];
            let mut qt = [Fp5::ZERO; K];
            let mut dq = [Fp5::ZERO; K];
            for k in 0..K {
                pt[k] = p_r[k][2 * j];
                dp[k] = p_r[k][2 * j + 1] - pt[k];
                qt[k] = q_r[k][2 * j];
                dq[k] = q_r[k][2 * j + 1] - qt[k];
            }
            // t = 0
            let (gp0, gq0) = eval_frac_gate::<K>(&pt, &qt);
            h[0] += e * (gp0 + lam * gq0);
            // Jump directly from t = 0 to t = 2!
            for k in 0..K {
                pt[k] += dp[k] + dp[k];
                qt[k] += dq[k] + dq[k];
            }
            for t in 2..N_PTS {
                let (gp, gq) = eval_frac_gate::<K>(&pt, &qt);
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
                let mut tot = [Fp5::ZERO; N_PTS];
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
        h[1] = (cur_sum - (Fp5::ONE - tk) * h[0]) * tk.inv();

        flat_polys.push(h[0]);
        tr.absorb_fp5(0x60, h[0]);
        for t in 2..N_PTS {
            flat_polys.push(h[t]);
            tr.absorb_fp5(0x61, h[t]);
        }
        let r = tr.challenge_fp5_nonzero();
        challenges.push(r);
        cur_sum = eval_deg_n::<N_PTS>(&h, r);

        for k in 0..K {
            p[k] = fold_fp5_vec(&p[k], r);
            q[k] = fold_fp5_vec(&q[k], r);
        }
    }

    let vp = std::array::from_fn(|k| p[k][0]);
    let vq = std::array::from_fn(|k| q[k][0]);
    let v_mask = mask.eval_at(&challenges);
    debug_assert_eq!(
        {
            let (gp, gq) = eval_frac_gate::<K>(&vp, &vq);
            gp + lam * gq + rho * v_mask
        },
        cur_sum
    );
    (challenges, flat_polys, vp, vq, v_mask)
}

/// 18-core CFS17 Zero-Knowledge Masked Degree-2 Sumcheck Prover for:
/// `sum_y (M(y) * poly_w(y) + rho * R_sc3(y)) = target_sum + rho * S_R3`!
/// Runs Round 0 directly in base field `Fp` (`ePrint 2024/1046`) and recovers `g1 = cur_sum - g0` (saves 33% muls)!
fn prove_linear_dot_sumcheck_zk(
    mut m_vec: Vec<Fp5>,
    poly_w: &[Fp],
    target_sum: Fp5,
    mask: &CfsMask,
    rho: Fp5,
    s_mask: Fp5,
    tr: &mut Transcript,
) -> (Vec<Fp5>, Vec<Fp5>, Fp5, Fp5) {
    let m = m_vec.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * 2);
    let mut cur_sum = target_sum + rho * s_mask;
    let nt = num_threads();

    // Round 0 directly on base-field `poly_w: &[Fp]` (only `g0` and `g2`; `g1 = cur_sum - g0`)!
    let half0 = m_vec.len() / 2;
    let (mut g0, mut g2) = if half0 < 4096 {
        let (mut g0, mut g2) = (Fp5::ZERO, Fp5::ZERO);
        for j in 0..half0 {
            let m0 = m_vec[2 * j]; let m1 = m_vec[2 * j + 1];
            let w0 = poly_w[2 * j]; let w1 = poly_w[2 * j + 1];
            g0 += m0.scale_fp(w0);
            g2 += ((m1 + m1) - m0).scale_fp((w1 + w1) - w0);
        }
        (g0, g2)
    } else {
        let chunk = (half0 + nt - 1) / nt;
        let m_r = &m_vec;
        thread::scope(|s| {
            let handles: Vec<_> = (0..nt)
                .map(|t| {
                    let lo = t * chunk;
                    let hi = ((t + 1) * chunk).min(half0);
                    s.spawn(move || {
                        let (mut g0, mut g2) = (Fp5::ZERO, Fp5::ZERO);
                        for j in lo..hi {
                            let m0 = m_r[2 * j]; let m1 = m_r[2 * j + 1];
                            let w0 = poly_w[2 * j]; let w1 = poly_w[2 * j + 1];
                            g0 += m0.scale_fp(w0);
                            g2 += ((m1 + m1) - m0).scale_fp((w1 + w1) - w0);
                        }
                        (g0, g2)
                    })
                })
                .collect();
            let mut tot = (Fp5::ZERO, Fp5::ZERO);
            for h in handles {
                let x = h.join().unwrap();
                tot.0 += x.0; tot.1 += x.1;
            }
            tot
        })
    };
    let rm0 = mask.round_evals(0, &challenges);
    g0 += rho * rm0[0];
    g2 += rho * rm0[2];
    let g1 = cur_sum - g0;
    flat_polys.push(g0);
    flat_polys.push(g2);
    tr.absorb_fp5(0x46, g0);
    tr.absorb_fp5(0x47, g2);
    let r0 = tr.challenge_fp5();
    challenges.push(r0);
    cur_sum = eval_deg2_012(g0, g1, g2, r0);

    m_vec = fold_fp5_vec(&m_vec, r0);
    let mut w_vec = fold_fp_to_fp5_vec(poly_w, r0);

    for round_k in 1..m {
        let half = m_vec.len() / 2;
        let (mut g0, mut g2) = if half < 4096 {
            let (mut g0, mut g2) = (Fp5::ZERO, Fp5::ZERO);
            for j in 0..half {
                let m0 = m_vec[2 * j]; let m1 = m_vec[2 * j + 1];
                let w0 = w_vec[2 * j]; let w1 = w_vec[2 * j + 1];
                g0 += m0 * w0;
                g2 += ((m1 + m1) - m0) * ((w1 + w1) - w0);
            }
            (g0, g2)
        } else {
            let chunk = (half + nt - 1) / nt;
            let (m_r, w_r) = (&m_vec, &w_vec);
            thread::scope(|s| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        s.spawn(move || {
                            let (mut g0, mut g2) = (Fp5::ZERO, Fp5::ZERO);
                            for j in lo..hi {
                                let m0 = m_r[2 * j]; let m1 = m_r[2 * j + 1];
                                let w0 = w_r[2 * j]; let w1 = w_r[2 * j + 1];
                                g0 += m0 * w0;
                                g2 += ((m1 + m1) - m0) * ((w1 + w1) - w0);
                            }
                            (g0, g2)
                        })
                    })
                    .collect();
                let mut tot = (Fp5::ZERO, Fp5::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1;
                }
                tot
            })
        };
        let rmk = mask.round_evals(round_k, &challenges);
        g0 += rho * rmk[0];
        g2 += rho * rmk[2];
        let g1 = cur_sum - g0;

        flat_polys.push(g0);
        flat_polys.push(g2);
        tr.absorb_fp5(0x46, g0);
        tr.absorb_fp5(0x47, g2);
        let r = tr.challenge_fp5();
        challenges.push(r);
        cur_sum = eval_deg2_012(g0, g1, g2, r);

        m_vec = fold_fp5_vec(&m_vec, r);
        w_vec = fold_fp5_vec(&w_vec, r);
    }

    let v_mask = mask.eval_at(&challenges);
    debug_assert_eq!(m_vec[0] * w_vec[0] + rho * v_mask, cur_sum);
    (challenges, flat_polys, w_vec[0], v_mask)
}

/// Prover helper: build dense `M_priv[0..N_w]` + `pub_total` across `ZkPolyLayout`, including
/// R1CS, LogUp lookups/tables, 20 cyclic LogUp blinding pairs, and all CFS17 mask checks (SC1 + GKR)!
fn build_batched_linear_query_zk(
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    pub_inputs: &[Fp],
    r_c: &[Fp5],
    r_bot: &[Fp5],
    beta: Fp5,
    gamma: Fp5,
    lam_abc: [Fp5; 3],
    lam_p: &[Fp5; LOGUP_BOT_K],
    lam_q: &[Fp5; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, Option<&[Fp5]>, &[Fp5], Fp5, Fp5)], // (start_slot, m, deg, eq_tau, r, lam_sum, lam_eval)
) -> (Vec<Fp5>, Fp5) {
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
        let mut m_priv = vec![Fp5::ZERO; n_w];
        let mut pub_tot = Fp5::ZERO;
        let mut pub_extra = Fp5::ZERO;
        let mut add_lc_weighted = |lc: &crate::r1cs::LinearComb, w_coeff: Fp5| {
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
            pub_extra += lqe * (beta - Fp5::from_fp(Fp::new(q.table_id)));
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
        let partials: Vec<(Vec<Fp5>, Fp5)> = thread::scope(|s| {
            let handles: Vec<_> = (0..workers)
                .map(|w| {
                    let c_lo = w * c_chunk;
                    let c_hi = ((w + 1) * c_chunk).min(cs.constraints.len());
                    let l_lo = w * l_chunk;
                    let l_hi = ((w + 1) * l_chunk).min(l_len);
                    s.spawn(move || {
                        let mut lm = vec![Fp5::ZERO; n_w];
                        let mut l_pub = Fp5::ZERO;
                        let mut l_pub_extra = Fp5::ZERO;
                        let mut add_lc = |lc: &crate::r1cs::LinearComb, w_coeff: Fp5| {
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
                            l_pub_extra += lqe * (beta - Fp5::from_fp(Fp::new(q.table_id)));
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

    // Table rows `idx = L + flat_t`
    let mut flat_t = 0usize;
    for tab in &cs.tables {
        let tid_fp5 = Fp5::from_fp(Fp::new(tab.id));
        for row in &tab.rows {
            let idx = l_len + flat_t;
            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
            let e = eq_b[j];
            let mut t_val = tid_fp5;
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

    // Remaining non-reserved padding slots `(L + T) .. (5 * (N_bot - 8))` (`p = 0, q = 1`)
    let total_real_slots = LOGUP_BOT_K * (n_bot - LOGUP_BLIND_BUCKETS);
    for idx in (l_len + t_len)..total_real_slots {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        pub_total += lam_q[k] * eq_b[j];
    }

    // 20 Cyclic Cancelling LogUp Blinding Pairs across all 4 quarters & all 5 lanes!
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
            // Positive slot: p = +m, q = beta - r
            m_priv[idx_m] += lam_p[k] * e_pos;
            pub_total += (lam_q[k] * e_pos) * beta;
            m_priv[idx_r] -= lam_q[k] * e_pos;
            // Negative slot: p = -m, q = beta - r
            m_priv[idx_m] -= lam_p[k] * e_neg;
            pub_total += (lam_q[k] * e_neg) * beta;
            m_priv[idx_r] -= lam_q[k] * e_neg;
        }
    }

    // CFS17 Mask Sum & Evaluation Linear Checks (SC1 + all GKR layers)
    for &(start_slot, m, deg, eq_tau, r, lam_sum, lam_eval) in mask_checks {
        for (p_idx, coeff) in cfs_mask_linear_terms(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval) {
            m_priv[p_idx] += coeff;
        }
    }

    (m_priv, pub_total)
}

/// Independent Verifier **ZERO-ALLOCATION 18-Core Read-Only Evaluator** across `ZkPolyLayout`!
fn eval_batched_linear_at_rw_par_zk(
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    pub_inputs: &[Fp],
    r_c: &[Fp5],
    r_bot: &[Fp5],
    r_w: &[Fp5],
    beta: Fp5,
    gamma: Fp5,
    lam_abc: [Fp5; 3],
    lam_p: &[Fp5; LOGUP_BOT_K],
    lam_q: &[Fp5; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, Option<&[Fp5]>, &[Fp5], Fp5, Fp5)],
) -> (Fp5, Fp5) {
    let eq_c = build_eq_table(r_c);
    let eq_b = build_eq_table(r_bot);
    let eq_w = build_eq_table(r_w);
    let n_bot = eq_b.len();
    let num_pub = cs.num_pub;
    let num_priv = layout.num_priv;
    let l_len = cs.lookups.len();
    let t_len = layout.t_len;
    let nt = num_threads();

    let mut tab_starts = Vec::with_capacity(cs.tables.len());
    let mut acc_t = 0usize;
    for tab in &cs.tables {
        tab_starts.push(acc_t);
        acc_t += tab.rows.len();
    }

    let c_chunk = (cs.constraints.len() + nt - 1) / nt;
    let l_chunk = (l_len + nt - 1) / nt;
    let eq_c_r = &eq_c;
    let eq_b_r = &eq_b;
    let eq_w_r = &eq_w;

    let (mut m_at_rw, mut pub_total) = thread::scope(|s| {
        let handles: Vec<_> = (0..nt)
            .map(|t| {
                let c_lo = t * c_chunk;
                let c_hi = ((t + 1) * c_chunk).min(cs.constraints.len());
                let l_lo = t * l_chunk;
                let l_hi = ((t + 1) * l_chunk).min(l_len);
                s.spawn(move || {
                    let mut lm = Fp5::ZERO;
                    let mut lpub = Fp5::ZERO;
                    let mut lpub_extra = Fp5::ZERO;
                    let mut eval_lc_dot = |lc: &crate::r1cs::LinearComb, w_coeff: Fp5| {
                        let mut priv_acc = Fp5::ZERO;
                        let mut pub_acc = Fp5::ZERO;
                        for &(var, c_fp) in &lc.terms {
                            if var == 0 {
                                pub_acc += Fp5::from_fp(c_fp);
                            } else if var <= num_pub {
                                pub_acc += Fp5::from_fp(c_fp * pub_inputs[var - 1]);
                            } else {
                                let p_idx = layout.slot_to_poly_idx(var - (1 + num_pub));
                                priv_acc += eq_w_r[p_idx].scale_fp(c_fp);
                            }
                        }
                        if priv_acc != Fp5::ZERO {
                            lm += w_coeff * priv_acc;
                        }
                        if pub_acc != Fp5::ZERO {
                            lpub += w_coeff * pub_acc;
                        }
                    };
                    for i in c_lo..c_hi {
                        let (ref a, ref b, ref c) = cs.constraints[i];
                        let e = eq_c_r[i];
                        eval_lc_dot(a, lam_abc[0] * e);
                        eval_lc_dot(b, lam_abc[1] * e);
                        eval_lc_dot(c, lam_abc[2] * e);
                    }
                    for idx in l_lo..l_hi {
                        let q = &cs.lookups[idx];
                        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                        let e = eq_b_r[j];
                        lpub_extra += lam_p[k] * e;
                        let lqe = lam_q[k] * e;
                        lpub_extra += lqe * (beta - Fp5::from_fp(Fp::new(q.table_id)));
                        let neg_lqe = -lqe;
                        let mut g_pow = gamma;
                        for col in &q.cols {
                            eval_lc_dot(col, neg_lqe * g_pow);
                            g_pow *= gamma;
                        }
                    }
                    (lm, lpub + lpub_extra)
                })
            })
            .collect();
        let mut tot = (Fp5::ZERO, Fp5::ZERO);
        for h in handles {
            let x = h.join().unwrap();
            tot.0 += x.0;
            tot.1 += x.1;
        }
        tot
    });

    // Public table rows
    for (tab, &start_t) in cs.tables.iter().zip(tab_starts.iter()) {
        let tid_fp5 = Fp5::from_fp(Fp::new(tab.id));
        let rows = &tab.rows;
        if rows.len() < 2048 {
            for (local_i, row) in rows.iter().enumerate() {
                let flat_t = start_t + local_i;
                let idx = l_len + flat_t;
                let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                let e = eq_b[j];
                let mut t_val = tid_fp5;
                let mut g_pow = gamma;
                for &elem in row {
                    t_val += g_pow.scale_fp(elem);
                    g_pow *= gamma;
                }
                pub_total += (lam_q[k] * e) * (beta - t_val);
                let p_idx = layout.slot_to_poly_idx(num_priv + flat_t);
                m_at_rw -= (lam_p[k] * e) * eq_w[p_idx];
            }
        } else {
            let chunk = (rows.len() + nt - 1) / nt;
            let (tm, tpub) = thread::scope(|s| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(rows.len());
                        s.spawn(move || {
                            let mut lm = Fp5::ZERO;
                            let mut lpub = Fp5::ZERO;
                            for local_i in lo..hi {
                                let flat_t = start_t + local_i;
                                let idx = l_len + flat_t;
                                let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                                let e = eq_b_r[j];
                                let mut t_val = tid_fp5;
                                let mut g_pow = gamma;
                                for &elem in &rows[local_i] {
                                    t_val += g_pow.scale_fp(elem);
                                    g_pow *= gamma;
                                }
                                lpub += (lam_q[k] * e) * (beta - t_val);
                                let p_idx = layout.slot_to_poly_idx(num_priv + flat_t);
                                lm -= (lam_p[k] * e) * eq_w_r[p_idx];
                            }
                            (lm, lpub)
                        })
                    })
                    .collect();
                let mut tot = (Fp5::ZERO, Fp5::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0;
                    tot.1 += x.1;
                }
                tot
            });
            m_at_rw += tm;
            pub_total += tpub;
        }
    }

    // Non-reserved padding slots
    let total_real_slots = LOGUP_BOT_K * (n_bot - LOGUP_BLIND_BUCKETS);
    for idx in (l_len + t_len)..total_real_slots {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        pub_total += lam_q[k] * eq_b[j];
    }

    // 20 Cyclic Cancelling LogUp Blinding Pairs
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
            let eq_m = eq_w[layout.slot_to_poly_idx(slot_m)];
            let eq_r = eq_w[layout.slot_to_poly_idx(slot_r)];
            m_at_rw += (lam_p[k] * e_pos) * eq_m;
            pub_total += (lam_q[k] * e_pos) * beta;
            m_at_rw -= (lam_q[k] * e_pos) * eq_r;
            m_at_rw -= (lam_p[k] * e_neg) * eq_m;
            pub_total += (lam_q[k] * e_neg) * beta;
            m_at_rw -= (lam_q[k] * e_neg) * eq_r;
        }
    }

    // CFS17 Mask Checks (SC1 + all GKR layers)
    for &(start_slot, m, deg, eq_tau, r, lam_sum, lam_eval) in mask_checks {
        for (p_idx, coeff) in cfs_mask_linear_terms(layout, start_slot, m, deg, eq_tau, r, lam_sum, lam_eval) {
            m_at_rw += coeff * eq_w[p_idx];
        }
    }

    (m_at_rw, pub_total)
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

/// REAL **Zero-Knowledge** Spartan-WHIR + 5-ary/4-ary LogUp-GKR + Single-Poly WHIR Prover!
pub fn spartan_whir_prove(
    cs: &ConstraintSystem,
    journal: &[u8],
    cfg: &WhirConfig,
) -> (Vec<u8>, SpartanWhirStats) {
    let t0 = Instant::now();
    let mults = cs.check_and_build_multiplicities().expect("witness must satisfy R1CS+LogUp");
    let pub_inputs = &cs.z[1..1 + cs.num_pub];
    let priv_vars = &cs.z[1 + cs.num_pub..];

    let layout = ZkPolyLayout::compute(cs);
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

    // 0. Seed OS CSPRNG & fill ALL `poly_w` slots with fresh uniform randomness first (parallel)!
    let mut rng = ZkRng::from_os_entropy();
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

    // Write real witness + table multiplicities into alternating-chunk logical slots!
    for (i, &v) in priv_vars.iter().enumerate() {
        poly_w[layout.slot_to_poly_idx(i)] = v;
    }
    for (i, &m) in mults.iter().enumerate() {
        poly_w[layout.slot_to_poly_idx(layout.num_priv + i)] = m;
    }

    // Sample 20 fresh `(m, r)` pairs for cyclic LogUp-GKR blinding and commit them inside `poly_w`!
    let mut logup_blind_mr = [(Fp::ZERO, Fp::ZERO); LOGUP_BLIND_PAIRS];
    for i in 0..LOGUP_BLIND_PAIRS {
        let m_val = rng.next_fp();
        let r_val = rng.next_fp();
        logup_blind_mr[i] = (m_val, r_val);
        let slot_m = layout.logup_blind_start + 2 * i;
        poly_w[layout.slot_to_poly_idx(slot_m)] = m_val;
        poly_w[layout.slot_to_poly_idx(slot_m + 1)] = r_val;
    }

    // Sample CFS17 separable masks for SC1 (Gruen deg 2), every LogUp-GKR layer (Gruen deg 4/5), and SC3 (deg 2)!
    let mask_sc1 = CfsMask::sample(layout.log_c, SC1_DEG, &mut rng);
    mask_sc1.write_to_poly(&mut poly_w, &layout, layout.sc1_mask_start);

    let mut mask_gkr: Vec<CfsMask> = Vec::with_capacity(layout.gkr_mask_starts.len());
    for &(start_slot, m_l, deg_l) in &layout.gkr_mask_starts {
        let mk = CfsMask::sample(m_l, deg_l, &mut rng);
        mk.write_to_poly(&mut poly_w, &layout, start_slot);
        mask_gkr.push(mk);
    }

    let mask_sc3 = CfsMask::sample(layout.log_w as usize, 2, &mut rng);
    mask_sc3.write_to_poly(&mut poly_w, &layout, layout.sc3_mask_start);

    // 1. Commit to ZK-blinded `poly_w` via Streaming Single-Poly WHIR Merkle Tree (log_w = 19!)
    let (tree_w, root_w) = whir_commit(cfg, &poly_w);

    let mut tr = Transcript::new(b"bip32-pq-zkp:zk-spartan-whir-gkr:v7");
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    // 2. Squeeze LogUp challenges `beta, gamma`, build bottom 5-ary fraction lanes `(bot_p, bot_q)`!
    let beta = tr.challenge_fp5();
    let gamma = tr.challenge_fp5();

    let mut raw_d = vec![Fp5::ONE; l_len + t_len];
    if l_len >= 4096 {
        let l_chunk = (l_len + nt - 1) / nt;
        let z_ref = &cs.z;
        let lookups_ref = &cs.lookups;
        thread::scope(|sc| {
            for (t, dc) in raw_d[..l_len].chunks_mut(l_chunk).enumerate() {
                let start = t * l_chunk;
                sc.spawn(move || {
                    for off in 0..dc.len() {
                        let q = &lookups_ref[start + off];
                        let mut f_val = Fp5::from_fp(Fp::new(q.table_id));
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
            let mut f_val = Fp5::from_fp(Fp::new(q.table_id));
            let mut g_pow = gamma;
            for col in &q.cols {
                f_val += g_pow.scale_fp(col.eval(&cs.z));
                g_pow *= gamma;
            }
            raw_d[idx] = beta - f_val;
        }
    }

    let mut flat_t = 0usize;
    for tab in &cs.tables {
        let tid = Fp5::from_fp(Fp::new(tab.id));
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

    let mut bot_p: [Vec<Fp5>; LOGUP_BOT_K] = std::array::from_fn(|_| vec![Fp5::ZERO; n_bot]);
    let mut bot_q: [Vec<Fp5>; LOGUP_BOT_K] = std::array::from_fn(|_| vec![Fp5::ONE; n_bot]);
    for idx in 0..l_len {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        bot_p[k][j] = Fp5::ONE;
        bot_q[k][j] = raw_d[idx];
    }
    for t_i in 0..t_len {
        let idx = l_len + t_i;
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        bot_p[k][j] = -Fp5::from_fp(mults[t_i]);
        bot_q[k][j] = raw_d[idx];
    }
    drop(raw_d);

    // Insert the 20 cyclic cancelling blinding pairs across all 4 quarters & all 5 lanes!
    let q_sz = n_bot / 4;
    for t in 0..4usize {
        let j_pos = (t + 1) * q_sz - 2;
        let j_neg = (((t + 1) % 4) + 1) * q_sz - 1;
        for k in 0..LOGUP_BOT_K {
            let (m_fp, r_fp) = logup_blind_mr[t * LOGUP_BOT_K + k];
            let m_val = Fp5::from_fp(m_fp);
            let q_val = beta - Fp5::from_fp(r_fp);
            bot_p[k][j_pos] = m_val;
            bot_q[k][j_pos] = q_val;
            bot_p[k][j_neg] = -m_val;
            bot_q[k][j_neg] = q_val;
        }
    }

    // Build 5-ary -> 4-ary GKR fraction tree bottom-up!
    let mut gkr_layers: Vec<(Vec<Fp5>, Vec<Fp5>)> = Vec::new();
    {
        let mut p0 = vec![Fp5::ZERO; n_bot];
        let mut q0 = vec![Fp5::ONE; n_bot];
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
                            let (gp, gq) = eval_frac_gate::<LOGUP_BOT_K>(&ps, &qs);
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
                let (gp, gq) = eval_frac_gate::<LOGUP_BOT_K>(&ps, &qs);
                p0[j] = gp;
                q0[j] = gq;
            }
        }
        gkr_layers.push((p0, q0));
    }
    while gkr_layers.last().unwrap().0.len() > n_top {
        let (prev_p, prev_q) = gkr_layers.last().unwrap();
        let next_len = prev_p.len() / LOGUP_UP_K;
        let mut np = vec![Fp5::ZERO; next_len];
        let mut nq = vec![Fp5::ONE; next_len];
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
                            let (gp, gq) = eval_frac_gate::<LOGUP_UP_K>(&ps, &qs);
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
                let (gp, gq) = eval_frac_gate::<LOGUP_UP_K>(&ps, &qs);
                np[j] = gp;
                nq[j] = gq;
            }
        }
        gkr_layers.push((np, nq));
    }

    // 3. Zero-Knowledge Gruen `eq`-Factored Masked Sumcheck 1 (Base-Field `Fp` Round 0 -> Degree 2)!
    let tau_c: Vec<Fp5> = (0..layout.log_c).map(|_| tr.challenge_fp5_nonzero()).collect();
    let s_r1 = mask_sc1.eq_weighted_sum(&tau_c);
    tr.absorb_fp5(0x48, s_r1);
    let rho_1 = tr.challenge_fp5();

    let mut az_fp = vec![Fp::ZERO; n_c];
    let mut bz_fp = vec![Fp::ZERO; n_c];
    let mut cz_fp = vec![Fp::ZERO; n_c];
    let c_len = cs.constraints.len();
    if c_len >= 4096 {
        let c_chunk = (c_len + nt - 1) / nt;
        let z_ref = &cs.z;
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
            az_fp[i] = a.eval(&cs.z);
            bz_fp[i] = b.eval(&cs.z);
            cz_fp[i] = c.eval(&cs.z);
        }
    }
    let (r_c, sc1_polys, v_a, v_b, v_c, v_r1) =
        prove_r1cs_zerocheck_zk(&tau_c, az_fp, bz_fp, cz_fp, &mask_sc1, rho_1, s_r1, &mut tr);
    tr.absorb_fp5(0x50, v_a);
    tr.absorb_fp5(0x51, v_b);
    tr.absorb_fp5(0x52, v_c);
    tr.absorb_fp5(0x53, v_r1);

    // 4. Zero-Knowledge Gruen `eq`-Factored Masked 4-ary + 5-ary LogUp-GKR Proof!
    let mut gkr_flat: Vec<Fp5> = Vec::with_capacity(520);
    let (top_p, top_q) = gkr_layers.last().unwrap();
    debug_assert_eq!(top_p.len(), n_top);
    #[cfg(debug_assertions)]
    {
        let mut frac_sum = Fp5::ZERO;
        for i in 0..n_top {
            assert_ne!(top_q[i], Fp5::ZERO, "LogUp-GKR top denominator is zero!");
            frac_sum += top_p[i] * top_q[i].inv();
        }
        assert_eq!(frac_sum, Fp5::ZERO, "LogUp-GKR top fractional sum != 0!");
    }
    gkr_flat.extend_from_slice(top_p);
    gkr_flat.extend_from_slice(top_q);
    for &v in top_p {
        tr.absorb_fp5(0x58, v);
    }
    for &v in top_q {
        tr.absorb_fp5(0x59, v);
    }

    let mut r_cur: Vec<Fp5> = (0..m_top).map(|_| tr.challenge_fp5_nonzero()).collect();
    let eq_top = build_eq_table(&r_cur);
    let mut claim_p = Fp5::ZERO;
    let mut claim_q = Fp5::ZERO;
    for i in 0..n_top {
        claim_p += top_p[i] * eq_top[i];
        claim_q += top_q[i] * eq_top[i];
    }

    let mut gkr_mask_records: Vec<(Vec<Fp5>, Vec<Fp5>, Fp5, Fp5)> = Vec::with_capacity(mask_gkr.len());
    let num_up_layers = gkr_layers.len() - 1;
    let mut gkr_mask_idx = 0usize;
    for layer_idx in (1..gkr_layers.len()).rev() {
        let (child_p, child_q) = &gkr_layers[layer_idx - 1];
        let out_len = child_p.len() / LOGUP_UP_K;
        let mut cp: [Vec<Fp5>; LOGUP_UP_K] = std::array::from_fn(|_| vec![Fp5::ZERO; out_len]);
        let mut cq: [Vec<Fp5>; LOGUP_UP_K] = std::array::from_fn(|_| vec![Fp5::ZERO; out_len]);
        for j in 0..out_len {
            for k in 0..LOGUP_UP_K {
                cp[k][j] = child_p[4 * j + k];
                cq[k][j] = child_q[4 * j + k];
            }
        }
        let lam = tr.challenge_fp5();
        let mk = &mask_gkr[gkr_mask_idx];
        let s_mk = mk.eq_weighted_sum(&r_cur);
        gkr_flat.push(s_mk);
        tr.absorb_fp5(0x5A, s_mk);
        let rho_mk = tr.challenge_fp5();

        let (r_next, sc_polys, vp, vq, v_mk) =
            prove_frac_gkr_layer_zk::<LOGUP_UP_K, LOGUP_UP_DEG, { LOGUP_UP_DEG + 1 }>(
                &r_cur, cp, cq, lam, claim_p + lam * claim_q, mk, rho_mk, s_mk, &mut tr,
            );
        gkr_flat.extend_from_slice(&sc_polys);
        gkr_flat.extend_from_slice(&vp);
        gkr_flat.extend_from_slice(&vq);
        gkr_flat.push(v_mk);
        for k in 0..LOGUP_UP_K {
            tr.absorb_fp5(0x62, vp[k]);
            tr.absorb_fp5(0x63, vq[k]);
        }
        tr.absorb_fp5(0x66, v_mk);
        gkr_mask_records.push((r_cur.clone(), r_next.clone(), s_mk, v_mk));
        gkr_mask_idx += 1;

        let u0 = tr.challenge_fp5_nonzero();
        let u1 = tr.challenge_fp5_nonzero();
        let o0 = Fp5::ONE - u0;
        let o1 = Fp5::ONE - u1;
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

    // Bottom 5-ary GKR layer (Gruen eq-factored CFS17 masked!)
    let lam_bot = tr.challenge_fp5();
    let mk_bot = &mask_gkr[gkr_mask_idx];
    let s_mk_bot = mk_bot.eq_weighted_sum(&r_cur);
    gkr_flat.push(s_mk_bot);
    tr.absorb_fp5(0x5A, s_mk_bot);
    let rho_bot = tr.challenge_fp5();

    let (r_bot, bot_sc_polys, vp_bot, vq_bot, v_mk_bot) =
        prove_frac_gkr_layer_zk::<LOGUP_BOT_K, LOGUP_BOT_DEG, { LOGUP_BOT_DEG + 1 }>(
            &r_cur, bot_p, bot_q, lam_bot, claim_p + lam_bot * claim_q, mk_bot, rho_bot, s_mk_bot, &mut tr,
        );
    gkr_flat.extend_from_slice(&bot_sc_polys);
    gkr_flat.extend_from_slice(&vp_bot);
    gkr_flat.extend_from_slice(&vq_bot);
    gkr_flat.push(v_mk_bot);
    for k in 0..LOGUP_BOT_K {
        tr.absorb_fp5(0x64, vp_bot[k]);
        tr.absorb_fp5(0x65, vq_bot[k]);
    }
    tr.absorb_fp5(0x66, v_mk_bot);
    gkr_mask_records.push((r_cur.clone(), r_bot.clone(), s_mk_bot, v_mk_bot));

    // 5. Zero-Knowledge Masked Sumcheck 3: Batched Linear Reduction over ZK-blinded `poly_w`!
    let lam_abc = [tr.challenge_fp5(), tr.challenge_fp5(), tr.challenge_fp5()];
    let lam_p: [Fp5; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp5());
    let lam_q: [Fp5; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp5());

    // Batch all CFS17 mask sum & eval checks (SC1 + all GKR layers) into Sumcheck 3!
    let lam_sc1_s = tr.challenge_fp5();
    let lam_sc1_e = tr.challenge_fp5();
    let mut gkr_lams = Vec::with_capacity(gkr_mask_records.len());
    for _ in 0..gkr_mask_records.len() {
        gkr_lams.push((tr.challenge_fp5(), tr.challenge_fp5()));
    }
    let mut mask_checks: Vec<(usize, usize, usize, Option<&[Fp5]>, &[Fp5], Fp5, Fp5)> =
        Vec::with_capacity(1 + gkr_mask_records.len());
    mask_checks.push((layout.sc1_mask_start, layout.log_c, SC1_DEG, Some(&tau_c), &r_c, lam_sc1_s, lam_sc1_e));
    for (idx, &(start_slot, m_l, deg_l)) in layout.gkr_mask_starts.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        mask_checks.push((
            start_slot, m_l, deg_l, Some(&gkr_mask_records[idx].0), &gkr_mask_records[idx].1, ls, le,
        ));
    }

    let (m_priv, pub_total) = build_batched_linear_query_zk(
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

    let s_r3 = mask_sc3.hypercube_sum();
    tr.absorb_fp5(0x49, s_r3);
    let rho_3 = tr.challenge_fp5();
    let (r_w, sc3_polys, v_w, v_r3) =
        prove_linear_dot_sumcheck_zk(m_priv, &poly_w, target_lin, &mask_sc3, rho_3, s_r3, &mut tr);
    tr.absorb_fp5(0x56, v_w);
    tr.absorb_fp5(0x57, v_r3);

    // 6. ONE Chained Single-Poly WHIR Opening Proof for BOTH `poly_w(r_w)` AND `R_sc3` sum/eval!
    let (scale_w, u_w) = mle_point_to_whir_pow_point(&r_w);
    let claim_whir_w = v_w * scale_w.inv();

    let beta_r3 = tr.challenge_fp5();
    let extra_terms = cfs_mask_linear_terms(
        &layout, layout.sc3_mask_start, layout.log_w as usize, 2, None, &r_w, Fp5::ONE, beta_r3,
    );
    let extra_val = s_r3 + beta_r3 * v_r3;

    let (whir_proof, whir_res) = whir_prove_chained(
        cfg,
        &mut tr,
        &poly_w,
        &tree_w,
        &u_w,
        claim_whir_w,
        Some((&extra_terms, extra_val)),
    );
    // Securely wipe blinded witness polynomial & blinding scalars after proving!
    zeroize_fp(&mut poly_w);
    for (m_v, r_v) in logup_blind_mr.iter_mut() {
        zeroize_fp(std::slice::from_mut(m_v));
        zeroize_fp(std::slice::from_mut(r_v));
    }
    drop(mask_sc1);
    drop(mask_gkr);
    drop(mask_sc3);
    drop(rng);

    // 7. Serialize Complete Self-Contained Zero-Knowledge Proof!
    let mut out = Vec::with_capacity(whir_proof.len() + 12_000);
    out.extend_from_slice(&root_w[0..cfg.digest_bytes]);

    let sc1_start = out.len();
    pack_fp5_slice(&[s_r1], &mut out);
    pack_fp5_slice(&sc1_polys, &mut out);
    pack_fp5_slice(&[v_a, v_b, v_c, v_r1], &mut out);
    let sc1_bytes = out.len() - sc1_start;

    let gkr_start = out.len();
    pack_fp5_slice(&gkr_flat, &mut out);
    let gkr_bytes = out.len() - gkr_start;

    let sc3_start = out.len();
    pack_fp5_slice(&[s_r3], &mut out);
    pack_fp5_slice(&sc3_polys, &mut out);
    pack_fp5_slice(&[v_w, v_r3], &mut out);
    let sc3_bytes = out.len() - sc3_start;

    out.extend_from_slice(&(whir_proof.len() as u32).to_le_bytes());
    out.extend_from_slice(&whir_proof);

    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let total_proof_bytes = out.len();
    (
        out,
        SpartanWhirStats {
            num_constraints: cs.constraints.len(),
            num_priv_vars: priv_vars.len(),
            num_lookups: l_len,
            num_table_rows: t_len,
            log_w: cfg.num_vars,
            zk_blind_slots: layout.total_blind_slots,
            gkr_layers: num_up_layers + 1,
            total_proof_bytes,
            sumcheck_bytes: sc1_bytes + sc3_bytes,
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

/// Independent Byte-Level Verifier for **Zero-Knowledge** Spartan-WHIR + 5-ary/4-ary LogUp-GKR!
pub fn spartan_whir_verify(
    cs: &ConstraintSystem,
    journal: &[u8],
    pub_inputs: &[Fp],
    cfg: &WhirConfig,
    proof: &[u8],
) -> Result<(), &'static str> {
    if pub_inputs.len() != cs.num_pub {
        return Err("spartan: wrong public input length");
    }
    let layout = ZkPolyLayout::compute(cs);
    if cfg.num_vars != layout.log_w {
        return Err("spartan: cfg.num_vars mismatch with ZkPolyLayout");
    }
    let l_len = cs.lookups.len();
    let t_len = layout.t_len;
    let n_bot = logup_gkr_n_bot(l_len, t_len);
    let m_bot = n_bot.trailing_zeros() as usize;
    let m_top = logup_gkr_m_top(m_bot);
    let n_top = 1usize << m_top;

    let mut pos = 0usize;
    let take_bytes = |p: &mut usize, len: usize| -> Result<&[u8], &'static str> {
        if *p + len > proof.len() {
            return Err("spartan: eof");
        }
        let s = &proof[*p..*p + len];
        *p += len;
        Ok(s)
    };
    let take_fp5 = |p: &mut usize, cnt: usize| -> Result<Vec<Fp5>, &'static str> {
        let (v, used) = unpack_fp5_slice(&proof[*p..], cnt).ok_or("spartan: bad packed fp5")?;
        *p += used;
        Ok(v)
    };

    let mut root_w = [0u8; 32];
    root_w[0..cfg.digest_bytes].copy_from_slice(take_bytes(&mut pos, cfg.digest_bytes)?);

    let mut tr = Transcript::new(b"bip32-pq-zkp:zk-spartan-whir-gkr:v7");
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    let beta = tr.challenge_fp5();
    let gamma = tr.challenge_fp5();

    // 1. Verify Zero-Knowledge Gruen `eq`-Factored Masked Sumcheck 1 (R1CS Zero-Check, degree 2!)
    let tau_c: Vec<Fp5> = (0..layout.log_c).map(|_| tr.challenge_fp5_nonzero()).collect();
    let s_r1 = take_fp5(&mut pos, 1)?[0];
    tr.absorb_fp5(0x48, s_r1);
    let rho_1 = tr.challenge_fp5();

    let sc1 = take_fp5(&mut pos, layout.log_c * SC1_DEG)?;
    let mut r_c = Vec::with_capacity(layout.log_c);
    let mut sum1 = rho_1 * s_r1;
    for (ch, &tk) in sc1.chunks_exact(SC1_DEG).zip(tau_c.iter()) {
        let (h0, h2) = (ch[0], ch[1]);
        let h1 = (sum1 - (Fp5::ONE - tk) * h0) * tk.inv();
        tr.absorb_fp5(0x40, h0);
        tr.absorb_fp5(0x41, h2);
        let r = tr.challenge_fp5();
        r_c.push(r);
        sum1 = eval_deg2_012(h0, h1, h2, r);
    }
    let v_abcr = take_fp5(&mut pos, 4)?;
    let (v_a, v_b, v_c, v_r1) = (v_abcr[0], v_abcr[1], v_abcr[2], v_abcr[3]);
    if (v_a * v_b - v_c) + rho_1 * v_r1 != sum1 {
        return Err("spartan: R1CS zero-check final evaluation failed");
    }
    tr.absorb_fp5(0x50, v_a);
    tr.absorb_fp5(0x51, v_b);
    tr.absorb_fp5(0x52, v_c);
    tr.absorb_fp5(0x53, v_r1);

    // 2. Verify Zero-Knowledge Gruen `eq`-Factored Masked 4-ary + 5-ary LogUp-GKR Tree!
    let mut expected_gkr_elems = 2 * n_top;
    let mut m_iter = m_top;
    while m_iter < m_bot {
        expected_gkr_elems += 1 + m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K + 1;
        m_iter += 2;
    }
    expected_gkr_elems += 1 + m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K + 1;

    let gkr_flat = take_fp5(&mut pos, expected_gkr_elems)?;
    let mut gp = 0usize;

    let top_p = &gkr_flat[gp..gp + n_top];
    gp += n_top;
    let top_q = &gkr_flat[gp..gp + n_top];
    gp += n_top;

    let mut frac_sum = Fp5::ZERO;
    for i in 0..n_top {
        if top_q[i] == Fp5::ZERO {
            return Err("spartan: LogUp-GKR zero top denominator");
        }
        frac_sum += top_p[i] * top_q[i].inv();
    }
    if frac_sum != Fp5::ZERO {
        return Err("spartan: LogUp-GKR top fractional sum != 0");
    }
    for &v in top_p {
        tr.absorb_fp5(0x58, v);
    }
    for &v in top_q {
        tr.absorb_fp5(0x59, v);
    }

    let mut r_cur: Vec<Fp5> = (0..m_top).map(|_| tr.challenge_fp5_nonzero()).collect();
    let eq_top = build_eq_table(&r_cur);
    let mut claim_p = Fp5::ZERO;
    let mut claim_q = Fp5::ZERO;
    for i in 0..n_top {
        claim_p += top_p[i] * eq_top[i];
        claim_q += top_q[i] * eq_top[i];
    }

    let mut gkr_mask_records: Vec<(Vec<Fp5>, Vec<Fp5>, Fp5, Fp5)> = Vec::with_capacity(layout.gkr_mask_starts.len());
    let mut m_cur = m_top;
    while m_cur < m_bot {
        let lam = tr.challenge_fp5();
        let s_mk = gkr_flat[gp];
        gp += 1;
        tr.absorb_fp5(0x5A, s_mk);
        let rho_mk = tr.challenge_fp5();

        let sc_slice = &gkr_flat[gp..gp + m_cur * LOGUP_UP_DEG];
        gp += m_cur * LOGUP_UP_DEG;
        let mut r_next = Vec::with_capacity(m_cur);
        let mut run_sum = claim_p + lam * claim_q + rho_mk * s_mk;
        for (ch, &tk) in sc_slice.chunks_exact(LOGUP_UP_DEG).zip(r_cur.iter()) {
            let mut h = [Fp5::ZERO; LOGUP_UP_DEG + 1];
            h[0] = ch[0];
            h[1] = (run_sum - (Fp5::ONE - tk) * h[0]) * tk.inv();
            tr.absorb_fp5(0x60, h[0]);
            for t in 2..=LOGUP_UP_DEG {
                h[t] = ch[t - 1];
                tr.absorb_fp5(0x61, h[t]);
            }
            let r = tr.challenge_fp5_nonzero();
            r_next.push(r);
            run_sum = eval_deg_n::<{ LOGUP_UP_DEG + 1 }>(&h, r);
        }
        let vp: [Fp5; LOGUP_UP_K] = gkr_flat[gp..gp + LOGUP_UP_K].try_into().unwrap();
        gp += LOGUP_UP_K;
        let vq: [Fp5; LOGUP_UP_K] = gkr_flat[gp..gp + LOGUP_UP_K].try_into().unwrap();
        gp += LOGUP_UP_K;
        let v_mk = gkr_flat[gp];
        gp += 1;

        let (gp_val, gq_val) = eval_frac_gate::<LOGUP_UP_K>(&vp, &vq);
        if (gp_val + lam * gq_val) + rho_mk * v_mk != run_sum {
            return Err("spartan: LogUp-GKR 4-ary layer check failed");
        }
        for k in 0..LOGUP_UP_K {
            tr.absorb_fp5(0x62, vp[k]);
            tr.absorb_fp5(0x63, vq[k]);
        }
        tr.absorb_fp5(0x66, v_mk);
        gkr_mask_records.push((r_cur.clone(), r_next.clone(), s_mk, v_mk));

        let u0 = tr.challenge_fp5_nonzero();
        let u1 = tr.challenge_fp5_nonzero();
        let o0 = Fp5::ONE - u0;
        let o1 = Fp5::ONE - u1;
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

    // Bottom 5-ary GKR layer (Gruen eq-factored)
    let lam_bot = tr.challenge_fp5();
    let s_mk_bot = gkr_flat[gp];
    gp += 1;
    tr.absorb_fp5(0x5A, s_mk_bot);
    let rho_bot = tr.challenge_fp5();

    let bot_sc = &gkr_flat[gp..gp + m_bot * LOGUP_BOT_DEG];
    gp += m_bot * LOGUP_BOT_DEG;
    let mut r_bot = Vec::with_capacity(m_bot);
    let mut run_bot = claim_p + lam_bot * claim_q + rho_bot * s_mk_bot;
    for (ch, &tk) in bot_sc.chunks_exact(LOGUP_BOT_DEG).zip(r_cur.iter()) {
        let mut h = [Fp5::ZERO; LOGUP_BOT_DEG + 1];
        h[0] = ch[0];
        h[1] = (run_bot - (Fp5::ONE - tk) * h[0]) * tk.inv();
        tr.absorb_fp5(0x60, h[0]);
        for t in 2..=LOGUP_BOT_DEG {
            h[t] = ch[t - 1];
            tr.absorb_fp5(0x61, h[t]);
        }
        let r = tr.challenge_fp5_nonzero();
        r_bot.push(r);
        run_bot = eval_deg_n::<{ LOGUP_BOT_DEG + 1 }>(&h, r);
    }
    let vp_bot: [Fp5; LOGUP_BOT_K] = gkr_flat[gp..gp + LOGUP_BOT_K].try_into().unwrap();
    gp += LOGUP_BOT_K;
    let vq_bot: [Fp5; LOGUP_BOT_K] = gkr_flat[gp..gp + LOGUP_BOT_K].try_into().unwrap();
    gp += LOGUP_BOT_K;
    let v_mk_bot = gkr_flat[gp];
    gp += 1;
    debug_assert_eq!(gp, gkr_flat.len());

    let (gp_bot, gq_bot) = eval_frac_gate::<LOGUP_BOT_K>(&vp_bot, &vq_bot);
    if (gp_bot + lam_bot * gq_bot) + rho_bot * v_mk_bot != run_bot {
        return Err("spartan: LogUp-GKR 5-ary bottom layer check failed");
    }
    for k in 0..LOGUP_BOT_K {
        tr.absorb_fp5(0x64, vp_bot[k]);
        tr.absorb_fp5(0x65, vq_bot[k]);
    }
    tr.absorb_fp5(0x66, v_mk_bot);
    gkr_mask_records.push((r_cur.clone(), r_bot.clone(), s_mk_bot, v_mk_bot));

    // 3. Replay Zero-Knowledge Masked Sumcheck 3 transcript -> `r_w`, then run 18-core zero-alloc pass!
    let lam_abc = [tr.challenge_fp5(), tr.challenge_fp5(), tr.challenge_fp5()];
    let lam_p: [Fp5; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp5());
    let lam_q: [Fp5; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp5());
    let lam_sc1_s = tr.challenge_fp5();
    let lam_sc1_e = tr.challenge_fp5();
    let mut gkr_lams = Vec::with_capacity(gkr_mask_records.len());
    for _ in 0..gkr_mask_records.len() {
        gkr_lams.push((tr.challenge_fp5(), tr.challenge_fp5()));
    }

    let s_r3 = take_fp5(&mut pos, 1)?[0];
    tr.absorb_fp5(0x49, s_r3);
    let rho_3 = tr.challenge_fp5();

    let log_w = layout.log_w as usize;
    let sc3 = take_fp5(&mut pos, log_w * 2)?;
    let mut r_w = Vec::with_capacity(log_w);
    for ch in sc3.chunks_exact(2) {
        let (g0, g2) = (ch[0], ch[1]);
        tr.absorb_fp5(0x46, g0);
        tr.absorb_fp5(0x47, g2);
        r_w.push(tr.challenge_fp5());
    }
    let vw_vr3 = take_fp5(&mut pos, 2)?;
    let (v_w, v_r3) = (vw_vr3[0], vw_vr3[1]);
    tr.absorb_fp5(0x56, v_w);
    tr.absorb_fp5(0x57, v_r3);

    let mut mask_checks: Vec<(usize, usize, usize, Option<&[Fp5]>, &[Fp5], Fp5, Fp5)> =
        Vec::with_capacity(1 + gkr_mask_records.len());
    mask_checks.push((layout.sc1_mask_start, layout.log_c, SC1_DEG, Some(&tau_c), &r_c, lam_sc1_s, lam_sc1_e));
    for (idx, &(start_slot, m_l, deg_l)) in layout.gkr_mask_starts.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        mask_checks.push((
            start_slot, m_l, deg_l, Some(&gkr_mask_records[idx].0), &gkr_mask_records[idx].1, ls, le,
        ));
    }

    let (m_at_rw, pub_total) = eval_batched_linear_at_rw_par_zk(
        cs, &layout, pub_inputs, &r_c, &r_bot, &r_w, beta, gamma, lam_abc, &lam_p, &lam_q, &mask_checks,
    );

    let mut sum3 = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total
        + lam_sc1_s * s_r1 + lam_sc1_e * v_r1 + rho_3 * s_r3;
    for k in 0..LOGUP_BOT_K {
        sum3 += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    for (idx, &(_, _, s_mk, v_mk)) in gkr_mask_records.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        sum3 += ls * s_mk + le * v_mk;
    }
    for (ch, &r) in sc3.chunks_exact(2).zip(r_w.iter()) {
        let (g0, g2) = (ch[0], ch[1]);
        let g1 = sum3 - g0;
        sum3 = eval_deg2_012(g0, g1, g2, r);
    }
    if m_at_rw * v_w + rho_3 * v_r3 != sum3 {
        return Err("spartan: batched linear dot final evaluation failed");
    }

    // 4. Verify ONE Chained Single-Poly WHIR Opening Proof for BOTH `poly_w(r_w)` AND `R_sc3`!
    let len_w = u32::from_le_bytes(take_bytes(&mut pos, 4)?.try_into().unwrap()) as usize;
    let whir_bytes = take_bytes(&mut pos, len_w)?;
    if pos != proof.len() {
        return Err("spartan: trailing bytes in proof");
    }

    let (scale_w, u_w) = mle_point_to_whir_pow_point(&r_w);
    let beta_r3 = tr.challenge_fp5();
    let extra_terms = cfs_mask_linear_terms(
        &layout, layout.sc3_mask_start, layout.log_w as usize, 2, None, &r_w, Fp5::ONE, beta_r3,
    );
    let extra_val = s_r3 + beta_r3 * v_r3;

    whir_verify_chained(
        cfg,
        &mut tr,
        &root_w,
        &u_w,
        v_w * scale_w.inv(),
        Some((&extra_terms, extra_val)),
        whir_bytes,
    )?;

    Ok(())
}

/// Self-test: builds a Sparse-Base4 XOR/Maj + R1CS circuit, generates TWO randomized ZK proofs
/// of the same witness, confirms unlinkability (distinct roots & bytes), verifies both, and
/// confirms adversarial forgery rejection!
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
        "selftest-zk",
        log_w,
        Regime::JohnsonBound,
        SecurityModel::QuantumQROM,
        100,
        32,
        hw_sha256_mhps,
        800.0,
        Some(12),
    );

    let journal = [0x42u8; 72];
    let (proof, mut stats) = spartan_whir_prove(&cs, &journal, &cfg);
    let (proof2, _) = spartan_whir_prove(&cs, &journal, &cfg);
    assert_ne!(&proof[0..32], &proof2[0..32], "ZK blinding must randomize commitment root!");
    assert_ne!(proof, proof2, "ZK blinding must randomize proofs of the same witness!");

    let t_v = Instant::now();
    spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj)], &cfg, &proof)
        .expect("honest ZK Spartan-WHIR+LogUp-GKR proof 1 MUST verify!");
    stats.verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
    spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj)], &cfg, &proof2)
        .expect("honest ZK Spartan-WHIR+LogUp-GKR proof 2 MUST verify!");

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

/// Number of independent randomized query/challenge trials run per profile in `verify_whir_zk_joint_rank`.
pub const ZK_JOINT_RANK_TRIALS: usize = 16;

/// Compute exact RREF nullspace basis `N ∈ F_p^{11 × 16}` of the `5 × 16` base-field folding map
/// `E[d][t] = eq(alphas_0[0..4], t).0[d]` (returns `(free_cols[11], basis[11][16])` with `E · N^T == 0`).
fn compute_local_fp_kernel_16(eq_local: &[Fp5]) -> ([usize; 11], [[Fp; 16]; 11]) {
    debug_assert_eq!(eq_local.len(), 16);
    let mut mat = [[Fp::ZERO; 16]; 5];
    for t in 0..16 {
        for d in 0..5 {
            mat[d][t] = eq_local[t].0[d];
        }
    }
    let mut piv_cols = [0usize; 5];
    let mut is_piv = [false; 16];
    let mut r = 0usize;
    for col in 0..16 {
        if r == 5 {
            break;
        }
        let Some(piv_rel) = (r..5).position(|row| mat[row][col] != Fp::ZERO) else {
            continue;
        };
        let piv = r + piv_rel;
        mat.swap(r, piv);
        let inv_p = mat[r][col].inv();
        for c in col..16 {
            mat[r][c] *= inv_p;
        }
        for row in 0..5 {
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
    assert_eq!(r, 5, "eq(alphas_0[0..4]) must span F_{{p^5}} over F_p (rank 5)");

    let mut free_cols = [0usize; 11];
    let mut fi = 0usize;
    for col in 0..16 {
        if !is_piv[col] {
            free_cols[fi] = col;
            fi += 1;
        }
    }
    assert_eq!(fi, 11);

    let mut basis = [[Fp::ZERO; 16]; 11];
    for k in 0..11 {
        let fc = free_cols[k];
        basis[k][fc] = Fp::ONE;
        for row in 0..5 {
            basis[k][piv_cols[row]] = -mat[row][fc];
        }
    }
    #[cfg(debug_assertions)]
    for k in 0..11 {
        let mut acc = Fp5::ZERO;
        for t in 0..16 {
            acc += eq_local[t].scale_fp(basis[k][t]);
        }
        assert_eq!(acc, Fp5::ZERO, "kernel basis vector must fold to 0 in F_{{p^5}}!");
    }
    (free_cols, basis)
}

/// Run ONE randomized trial of BOTH **Layer-1 exact `F_p` kernel Gaussian elimination** AND
/// **Layer-2 exact multi-round `F_{p^5}` Gaussian elimination** (including `SC3` `poly_w(r_w)`!).
fn verify_whir_zk_joint_rank_single_trial(cfg: &WhirConfig, trial: usize) -> (usize, usize, usize) {
    let n_rounds = cfg.fold_ks.len();
    let k0 = cfg.fold_ks[0] as usize;
    let q0 = cfg.queries[0];
    let coset0 = 1usize << k0;
    let n_sub = coset0 / 16; // 4 sub-blocks for k0=6, 8 for k0=7
    let per_slice_f1 = 512usize >> k0;
    let num_blind = ZkPolyLayout::SUBCUBE_SLICES; // 1,024 slices

    let mut tr = Transcript::new(b"bip32-pq-opt:zk-joint-rank-trial:v3");
    tr.absorb_bytes(0x01, cfg.name.as_bytes());
    tr.absorb_bytes(0x02, &(trial as u64).to_le_bytes());

    let alphas_0: Vec<Fp5> = (0..k0).map(|_| tr.challenge_fp5()).collect();
    let eq_local = build_eq_table(&alphas_0[0..4]);
    let eq_upper = build_eq_table(&alphas_0[4..k0]);
    let r_w: Vec<Fp5> = (0..19).map(|_| tr.challenge_fp5()).collect();
    let eq_rw_lo = build_eq_table(&r_w[0..9]);  // 512
    let eq_rw_hi = build_eq_table(&r_w[9..19]); // 1,024

    // Sample `q_0` distinct random Round-0 coset query points `y_0[qi] ∈ H_{20}`
    let w_dom = Fp::two_adic_root(20);
    let mut y0_exps = Vec::with_capacity(q0);
    while y0_exps.len() < q0 {
        let idx = tr.challenge_indices(1, 20)[0];
        if !y0_exps.contains(&idx) {
            y0_exps.push(idx);
        }
    }
    let y0_pts: Vec<Fp> = y0_exps.iter().map(|&e| w_dom.pow(e as u64)).collect();

    // =========================================================================
    // LAYER 1: EXACT `F_p` GAUSSIAN ELIMINATION ON THE `11,264`-DIM `F_p` KERNEL
    //          (Round-0 orthogonal cosets + R0 folding sumchecks + R0 OOD + SC3 `poly_w(r_w)`)
    // =========================================================================
    let (free_cols, kernel_basis) = compute_local_fp_kernel_16(&eq_local);

    // Group the `1,024` slices by their Round-0 `16`-element sub-block `sub = (bs(c) % coset0) / 16`!
    let mut sub_slices: Vec<Vec<usize>> = vec![Vec::new(); n_sub];
    for c in 0..num_blind {
        let bs = ZkPolyLayout::subcube_blind_start_19(c);
        sub_slices[(bs % coset0) / 16].push(c);
    }
    let m_blk = q0 + 4; // select `q_0 + 4` slices per sub-block -> exact column submatrix of `M_1`!
    let n_blocks = n_sub * 11;
    let mut sel_slices: Vec<Vec<usize>> = Vec::with_capacity(n_sub);
    for sub in 0..n_sub {
        assert!(
            sub_slices[sub].len() >= m_blk,
            "Layer-1 sub-block {} has {} slices < q_0+4={}",
            sub, sub_slices[sub].len(), m_blk
        );
        sel_slices.push(sub_slices[sub][..m_blk].to_vec());
    }

    // Build the `D` dense `F_p` rows across ALL `n_blocks * m_blk` selected kernel variables:
    //   - `35` rows: Round-0 internal folding sumcheck rounds `t = 0..3` `(g_t(0), g_t(2))` + `g_3(0)` (`7 Fp5 = 35 Fp`)
    //   - `5 * ood_samples` rows: Round-0 OOD evaluations `f_0(z_ood)` (`z_ood ∈ F_{p^5} \ F_p`)
    //   - `5` rows: `SC3` multilinear evaluation `poly_w(r_w)`!
    let total_sel_cols = n_blocks * m_blk;
    let mut dense_rows: Vec<Vec<Fp>> = Vec::with_capacity(35 + 5 * cfg.ood_samples + 5);

    // 1a. `SC3` `poly_w(r_w)` (`5` `F_p` rows)
    let mut sc3_rows = vec![vec![Fp::ZERO; total_sel_cols]; 5];
    for sub in 0..n_sub {
        for (si, &c) in sel_slices[sub].iter().enumerate() {
            let bs = ZkPolyLayout::subcube_blind_start_19(c);
            let hi = eq_rw_hi[c];
            for k in 0..11 {
                let col = (sub * 11 + k) * m_blk + si;
                let mut acc = Fp5::ZERO;
                for t in 0..16 {
                    acc += (hi * eq_rw_lo[bs + t]).scale_fp(kernel_basis[k][t]);
                }
                for d in 0..5 {
                    sc3_rows[d][col] = acc.0[d];
                }
            }
        }
    }
    dense_rows.extend(sc3_rows);

    // 1b. Round-0 `ood_samples` OOD evaluations (`5 * ood_samples` `F_p` rows)
    let mut z_oods_0 = Vec::with_capacity(cfg.ood_samples);
    for _ in 0..cfg.ood_samples {
        let z = loop {
            let cand = tr.challenge_fp5();
            if cand.0[1] != Fp::ZERO
                || cand.0[2] != Fp::ZERO
                || cand.0[3] != Fp::ZERO
                || cand.0[4] != Fp::ZERO
            {
                break cand;
            }
        };
        z_oods_0.push(z);
        let mut z_pows16 = [Fp5::ONE; 16];
        for t in 1..16 {
            z_pows16[t] = z_pows16[t - 1] * z;
        }
        // Precompute `z^(16*j)` for `j = 0..32` and `z^(512*c)` for `c = 0..1024`
        let z16 = z_pows16[15] * z;
        let mut z_step16 = [Fp5::ONE; 32];
        for j in 1..32 {
            z_step16[j] = z_step16[j - 1] * z16;
        }
        let z512 = z_step16[31] * z16;
        let mut z_step512 = vec![Fp5::ONE; num_blind];
        for c in 1..num_blind {
            z_step512[c] = z_step512[c - 1] * z512;
        }
        let mut ood_rows = vec![vec![Fp::ZERO; total_sel_cols]; 5];
        for sub in 0..n_sub {
            for (si, &c) in sel_slices[sub].iter().enumerate() {
                let bs = ZkPolyLayout::subcube_blind_start_19(c);
                let z_base = z_step512[c] * z_step16[bs / 16];
                for k in 0..11 {
                    let col = (sub * 11 + k) * m_blk + si;
                    let mut acc = Fp5::ZERO;
                    for t in 0..16 {
                        acc += (z_base * z_pows16[t]).scale_fp(kernel_basis[k][t]);
                    }
                    for d in 0..5 {
                        ood_rows[d][col] = acc.0[d];
                    }
                }
            }
        }
        dense_rows.extend(ood_rows);
    }

    // 1c. Round-0 internal folding sumcheck rounds `t = 0..4` (`W_0(x) = eq(r_w, x) + sum_o gamma_0^(o+1) * z_ood_o^x`,
    //     matching real WHIR!):
    //     - Rounds `t = 0, 1, 2` (`(g_t(0), g_t(2))`) and round `t = 3` (`g_3(0)`) = `35` `F_p` rows live in Layer 1 (`ker(E)`).
    //     - Note: on `ker(E)`, `g_3(alpha_3) == 0` identically, so `g_3(2)` is algebraically determined by
    //       `(g_3(0), g_2(alpha_2), g_3(alpha_3))` where `g_3(alpha_3)` vanishes on `ker(E)` and is verified in Layer 2!
    let gamma_0 = tr.challenge_fp5();
    let mut z_p16_all = Vec::with_capacity(z_oods_0.len());
    let mut z_s16_all = Vec::with_capacity(z_oods_0.len());
    let mut z_s512_all = Vec::with_capacity(z_oods_0.len());
    for &zo in &z_oods_0 {
        let mut p16 = [Fp5::ONE; 16];
        for t in 1..16 {
            p16[t] = p16[t - 1] * zo;
        }
        let z16 = p16[15] * zo;
        let mut s16 = [Fp5::ONE; 32];
        for j in 1..32 {
            s16[j] = s16[j - 1] * z16;
        }
        let z512 = s16[31] * z16;
        let mut s512 = vec![Fp5::ONE; num_blind];
        for c in 1..num_blind {
            s512[c] = s512[c - 1] * z512;
        }
        z_p16_all.push(p16);
        z_s16_all.push(s16);
        z_s512_all.push(s512);
    }

    // Track exact linear coefficients for local fold rounds `rd = 0..4` (`35` `F_p` rows: `g_0..g_2 (0,2)` + `g_3(0)`)!
    let mut sc_r0_rows = vec![vec![Fp::ZERO; total_sel_cols]; 35];
    let two = Fp5::from_fp(Fp::TWO);
    for sub in 0..n_sub {
        for (si, &c) in sel_slices[sub].iter().enumerate() {
            let bs = ZkPolyLayout::subcube_blind_start_19(c);
            let hi = eq_rw_hi[c];
            let mut w_loc = [Fp5::ZERO; 16];
            for t in 0..16 {
                w_loc[t] = hi * eq_rw_lo[bs + t];
            }
            let mut g_pow = gamma_0;
            for o in 0..z_oods_0.len() {
                let z_base = g_pow * z_s512_all[o][c] * z_s16_all[o][bs / 16];
                for t in 0..16 {
                    w_loc[t] += z_base * z_p16_all[o][t];
                }
                g_pow *= gamma_0;
            }
            for k in 0..11 {
                let col = (sub * 11 + k) * m_blk + si;
                let mut f_loc = [Fp5::ZERO; 16];
                for t in 0..16 {
                    f_loc[t] = Fp5::from_fp(kernel_basis[k][t]);
                }
                let mut w_cur = w_loc;
                let mut cur_len = 16usize;
                for rd in 0..4 {
                    let half = cur_len / 2;
                    let mut g0 = Fp5::ZERO;
                    let mut g2 = Fp5::ZERO;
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
                    for d in 0..5 {
                        sc_r0_rows[rd * 10 + d][col] = g0.0[d];
                        if rd < 3 {
                            sc_r0_rows[rd * 10 + 5 + d][col] = g2.0[d];
                        }
                    }
                    let a = alphas_0[rd];
                    let oma = Fp5::ONE - a;
                    for i in 0..half {
                        w_cur[i] = oma * w_cur[2 * i] + a * w_cur[2 * i + 1];
                        f_loc[i] = oma * f_loc[2 * i] + a * f_loc[2 * i + 1];
                    }
                    cur_len = half;
                }
            }
        }
    }
    dense_rows.extend(sc_r0_rows);

    // Exact block-Schur `F_p` Gaussian elimination across ALL `n_blocks * q_0` block-diagonal coset rows
    // AND all `dense_rows.len()` cross-coupled dense rows simultaneously!
    let mut schur_cols = Vec::with_capacity(n_blocks * 4);
    let mut layer1_rank = 0usize;
    for sub in 0..n_sub {
        // Build the exact `q_0 × m_blk` Vandermonde block for sub-block `sub` (shared across all `11` free offsets!)
        let mut blk_exps = Vec::with_capacity(m_blk);
        for &c in &sel_slices[sub] {
            let bs = ZkPolyLayout::subcube_blind_start_19(c);
            blk_exps.push((c * per_slice_f1 + (bs >> k0)) as u64);
        }
        let mut v_blk = vec![vec![Fp::ZERO; m_blk]; q0];
        for qi in 0..q0 {
            let y = y0_pts[qi];
            for si in 0..m_blk {
                v_blk[qi][si] = y.pow(blk_exps[si]);
            }
        }
        // RREF of `v_blk` (`q_0 × m_blk`) over `F_p`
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
        layer1_rank += 11 * q0;

        // Eliminate all `q_0` pivot columns of each `(sub, k)` block from EVERY dense row!
        for k in 0..11 {
            let _ = free_cols[k]; // explicitly binds free offset `free_cols[k]`
            let col_base = (sub * 11 + k) * m_blk;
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

    // Eliminate the reduced `dense_rows` (`44` rows) across the `schur_cols` (`4 * n_blocks >= 192` cols) over `F_p`!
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
    // LAYER 2: EXACT MULTI-ROUND `F_{p^5}` GAUSSIAN ELIMINATION ON `f_1` (`1,024` BLIND COLS)
    //          (Round-0 sub-block consistency + upper R0 sumcheck + SC3 `poly_w(r_w)` +
    //           Rounds 1..R-1 cosets/sumchecks/OOD + `FinalPoly`!)
    // =========================================================================
    let n_f1 = 1usize << (19 - k0);
    let mut cur_basis: Vec<Vec<(usize, Fp5)>> = vec![Vec::new(); n_f1];
    let mut slice_f1_idx = vec![0usize; num_blind];
    let mut slice_sub = vec![0usize; num_blind];
    for c in 0..num_blind {
        let bs = ZkPolyLayout::subcube_blind_start_19(c);
        let f1_idx = c * per_slice_f1 + (bs >> k0);
        slice_f1_idx[c] = f1_idx;
        slice_sub[c] = (bs % coset0) / 16;
        debug_assert!(cur_basis[f1_idx].is_empty());
        cur_basis[f1_idx].push((c, Fp5::ONE));
    }

    let mut rows: Vec<Vec<Fp5>> = Vec::new();

    // 2a. ALL `n_sub * q_0` quarter-folded Round-0 constraints `g_sub(y_i)` (strictly spanning `f_1(y_i)`!)
    for qi in 0..q0 {
        let y = y0_pts[qi];
        for sub in 0..n_sub {
            let mut row = vec![Fp5::ZERO; num_blind];
            for &c in &sub_slices[sub] {
                row[c] = Fp5::from_fp(y.pow(slice_f1_idx[c] as u64));
            }
            rows.push(row);
        }
    }

    // 2b. `g_3(alpha_3)` (closing round 3 -> round 4, covering `g_3(2)` on `im(E)`!) PLUS
    //     `2 * (k_0 - 4)` upper Round-0 internal folding sumcheck rows (rounds `t = 4..k_0` acting on `g_sub`!)
    {
        let n_mid = 1usize << (19 - 4); // `32,768` 16-folded slots
        let mut mid_w = vec![Fp5::ZERO; n_mid];
        let mut mid_basis: Vec<Vec<(usize, Fp5)>> = vec![Vec::new(); n_mid];
        let mut row_g3_alpha = vec![Fp5::ZERO; num_blind];
        for c in 0..num_blind {
            let bs = ZkPolyLayout::subcube_blind_start_19(c);
            let block_base = bs & !(coset0 - 1); // start of the `coset0`-sized Round-0 fold block containing `bs`
            let m_idx = c * 32 + (bs / 16);
            // Populate real `mid_w` across ALL `n_sub` quarters of this Round-0 fold block (matching real WHIR!)
            for sub_q in 0..n_sub {
                let off_q = block_base + sub_q * 16;
                let mut w_q = eq_rw_hi[c] * eq_rw_lo[off_q];
                let mut g_pow = gamma_0;
                for o in 0..z_oods_0.len() {
                    w_q += g_pow * z_s512_all[o][c] * z_s16_all[o][off_q / 16];
                    g_pow *= gamma_0;
                }
                mid_w[c * 32 + (off_q / 16)] = w_q;
            }
            let inv_up = eq_upper[slice_sub[c]].inv();
            row_g3_alpha[c] = mid_w[m_idx] * inv_up;
            mid_basis[m_idx].push((c, inv_up));
        }
        rows.push(row_g3_alpha);

        for rd in 4..k0 {
            let half = mid_basis.len() / 2;
            let mut row_g0 = vec![Fp5::ZERO; num_blind];
            let mut row_g2 = vec![Fp5::ZERO; num_blind];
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
            rows.push(row_g0);
            rows.push(row_g2);

            let a = alphas_0[rd];
            let oma = Fp5::ONE - a;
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
    }

    // 2c. `SC3` `poly_w(r_w)` evaluation row restricted to `f_1`'s `1,024` blind columns!
    {
        let mut row_sc3 = vec![Fp5::ZERO; num_blind];
        for c in 0..num_blind {
            let bs = ZkPolyLayout::subcube_blind_start_19(c);
            row_sc3[c] = eq_rw_hi[c] * eq_rw_lo[bs] * eq_upper[slice_sub[c]].inv();
        }
        rows.push(row_sc3);
    }

    // 2d. Trace EVERY intermediate & final round `r = 1 .. n_rounds`!
    for r in 1..n_rounds {
        let k_r = cfg.fold_ks[r] as usize;
        let q_r = cfg.queries[r];
        let k_coset = 1usize << k_r;
        let n_cur = cur_basis.len();
        let n_next = n_cur / k_coset;
        let alphas_r: Vec<Fp5> = (0..k_r).map(|_| tr.challenge_fp5()).collect();
        let mut w_vec: Vec<Fp5> = (0..n_cur).map(|_| tr.challenge_fp5()).collect();

        // OOD evaluations `f_r(z_ood)`
        for _ in 0..cfg.ood_samples {
            let z_ood = tr.challenge_fp5();
            let mut row = vec![Fp5::ZERO; num_blind];
            let mut zp = Fp5::ONE;
            for idx in 0..n_cur {
                for &(col, coef) in &cur_basis[idx] {
                    row[col] += zp * coef;
                }
                zp *= z_ood;
            }
            rows.push(row);
        }

        // `q_r * (K_r - 1)` randomized orthogonal coset openings
        let mut yr_exps = Vec::with_capacity(q_r);
        while yr_exps.len() < q_r {
            let idx = tr.challenge_indices(1, 20)[0];
            if !yr_exps.contains(&idx) {
                yr_exps.push(idx);
            }
        }
        for &exp in &yr_exps {
            let y = w_dom.pow(exp as u64);
            let mut y_pows = Vec::with_capacity(n_next);
            let mut cur = Fp::ONE;
            for _ in 0..n_next {
                y_pows.push(cur);
                cur *= y;
            }
            for u in 0..(k_coset - 1) {
                let mut row = vec![Fp5::ZERO; num_blind];
                for j in 0..n_next {
                    let yp = y_pows[j];
                    for &(col, coef) in &cur_basis[k_coset * j + u] {
                        row[col] += coef.scale_fp(yp);
                    }
                }
                rows.push(row);
            }
        }

        // `2 * k_r` WHIR internal folding sumcheck rows + exact basis fold
        for t in 0..k_r {
            let half = cur_basis.len() / 2;
            let mut row_g0 = vec![Fp5::ZERO; num_blind];
            let mut row_g2 = vec![Fp5::ZERO; num_blind];
            for i in 0..half {
                let w0 = w_vec[2 * i];
                let w1 = w_vec[2 * i + 1];
                let w2 = two * w1 - w0;
                for &(col, coef) in &cur_basis[2 * i] {
                    row_g0[col] += w0 * coef;
                    row_g2[col] -= w2 * coef;
                }
                for &(col, coef) in &cur_basis[2 * i + 1] {
                    row_g2[col] += two * w2 * coef;
                }
            }
            rows.push(row_g0);
            rows.push(row_g2);

            let a = alphas_r[t];
            let oma = Fp5::ONE - a;
            let mut next_basis = Vec::with_capacity(half);
            let mut next_w = Vec::with_capacity(half);
            for i in 0..half {
                next_w.push(oma * w_vec[2 * i] + a * w_vec[2 * i + 1]);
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
            w_vec = next_w;
        }
    }

    // 2e. All `2^{final_vars}` `FinalPoly` coefficients sent in the clear!
    for basis_entry in &cur_basis {
        let mut row = vec![Fp5::ZERO; num_blind];
        for &(col, coef) in basis_entry {
            row[col] += coef;
        }
        rows.push(row);
    }

    let total_rows = rows.len();
    assert!(
        total_rows <= num_blind,
        "Layer-2 F_{{p^5}} audit FAILED for '{}' (trial {}): {} rows > {} blind cols!",
        cfg.name, trial, total_rows, num_blind
    );

    // Exact Gaussian elimination over `F_{p^5}` directly on `M_2` (`total_rows × 1024`)!
    let mut rank = 0usize;
    for col in 0..num_blind {
        if rank == total_rows {
            break;
        }
        let Some(piv_rel) = rows[rank..].iter().position(|r| r[col] != Fp5::ZERO) else {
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
            if f != Fp5::ZERO {
                for c in col..num_blind {
                    r[c] -= f * piv_row[c];
                }
            }
        }
        rank += 1;
    }

    assert_eq!(
        rank, total_rows,
        "Layer-2 F_{{p^5}} joint-rank audit FAILED for '{}' (trial {}, fold_ks={:?}, queries={:?}, final_vars={}): rank {} < {} rows (out of {} blind cols)!",
        cfg.name, trial, cfg.fold_ks, cfg.queries, cfg.num_vars - cfg.fold_ks.iter().sum::<u32>(), rank, total_rows, num_blind
    );
    (layer1_rank, rank, num_blind)
}

/// Exact linear-algebraic **FULL MULTI-ROUND & MULTI-TRIAL** Zero-Knowledge Joint-Rank Verification!
///
/// Executes **`ZK_JOINT_RANK_TRIALS = 16` independent randomized query/challenge trials** in parallel
/// for `cfg` under our structured 3.125% subcube layout at `log_w = 19` (`1,024` slices × `16` pure
/// OS-CSPRNG `Fp` blinds = `16,384` structured blinds), checking BOTH layers via exact Gaussian elimination:
///   - **Layer 1 (Exact `F_p` Gaussian elimination on the `11,264`-dim `F_p` kernel orthogonal to `f_1`):**
///     Round-0 orthogonal coset openings + Round-0 internal folding sumchecks + Round-0 OOD + `SC3` `poly_w(r_w)`.
///   - **Layer 2 (Exact `F_{p^5}` Gaussian elimination across the `1,024` `f_1` blind columns):**
///     Round-0 quarter-folded consistency + upper Round-0 sumchecks + `SC3` `poly_w(r_w)` +
///     ALL intermediate/final orthogonal coset openings + WHIR internal folding sumchecks + OOD + `FinalPoly`.
pub fn verify_whir_zk_joint_rank(cfg: &WhirConfig) -> (usize, usize) {
    assert_eq!(cfg.num_vars, 19, "multi-round joint-rank verifier targets log_w = 19 subcube layout");
    let n_rounds = cfg.fold_ks.len();
    assert!(n_rounds >= 2, "expected at least 2 WHIR rounds");
    let k0 = cfg.fold_ks[0] as usize;
    assert!(
        (4..=8).contains(&k0),
        "expected k_0 ∈ 4..=8 so every 16-Fp subcube sits inside one Round-0 fold block"
    );

    // Structural uniform residue check across all `2^{k_0}` Round-0 coset residues
    let coset0 = 1usize << k0;
    let mut residue_counts = vec![0usize; coset0];
    for c in 0..ZkPolyLayout::SUBCUBE_SLICES {
        let bs = ZkPolyLayout::subcube_blind_start_19(c);
        for off in 0..ZkPolyLayout::SUBCUBE_BLIND_LEN {
            residue_counts[(bs + off) % coset0] += 1;
        }
    }
    let expected_per_res = (ZkPolyLayout::SUBCUBE_SLICES * ZkPolyLayout::SUBCUBE_BLIND_LEN) / coset0;
    for (u, &cnt) in residue_counts.iter().enumerate() {
        assert_eq!(cnt, expected_per_res, "Round-0 residue {} uneven blind count", u);
    }

    // Run all 16 randomized query/challenge trials in parallel across CPU threads!
    let results: Vec<(usize, usize, usize)> = thread::scope(|s| {
        let handles: Vec<_> = (0..ZK_JOINT_RANK_TRIALS)
            .map(|trial| s.spawn(move || verify_whir_zk_joint_rank_single_trial(cfg, trial)))
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let (_l1_rank, l2_rank, num_blind) = results[0];
    (l2_rank, num_blind)
}
