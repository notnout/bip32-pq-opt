//! Complete **Zero-Knowledge** Spartan-WHIR + 4-ary LogUp-GKR Prover, Binary Codec & Verifier
//! over KoalaBear `F_p` / `F_{p^4}`!
//!
//! Achieves **true zero-knowledge** (witness-hiding across ALL sumchecks, LogUp-GKR, and WHIR openings):
//!   1. **Chiesa–Forbes–Spooner (CFS17) Separable Masked Sumchecks** across:
//!      - Sumcheck 1 (R1CS Zero-Check, degree 3)
//!      - All `4-ary` & `5-ary` `LogUp-GKR` layers (degrees 5 & 6)
//!      - Sumcheck 3 (Batched Linear Reduction, degree 2)
//!      All mask polynomials are committed inside `poly_w` and verified via Sumcheck 3 / WHIR sparse batching!
//!   2. **Cyclic Cancelling LogUp-GKR Blinding Pairs:** 20 fresh OS-CSPRNG pairs `(+m/(β-r), -m/(β-r))`
//!      spanning all 4 top subtrees (`0↔1, 1↔2, 2↔3, 3↔0`) and all 5 bottom lanes — algebraically sums to 0
//!      while hiding all top fractions, layer claims, and bottom lane evaluations!
//!   3. **6-Pattern Rotating-Quarter Polynomial Blinding in `poly_w`:** `>52%` of `poly_w` (`547,888` independent
//!      OS-CSPRNG `Fp` elements across all 256 chunks: chunk `m ∈ 0..256` places data in quarter pair
//!      `data_quarters(m)` indexed by `(m + (m >> 2)) % 6` cycling all `C(4,2) = 6` quarter pairs
//!      `(0,1), (1,2), (2,3), (0,3), (0,2), (1,3)` and pure OS-CSPRNG randoms in the complementary two
//!      quarters). Verified by exact Gaussian elimination over `F_{p^4}` (`verify_whir_zk_joint_rank`)
//!      to achieve **full row rank** (`227/227` `pq100`, `241/241` `cl128`, `194/194` `cap128`) jointly
//!      across `FinalPoly`, all orthogonal coset openings, all WHIR internal folding sumchecks, and OOD!
//!   4. **Single Chained Fiat–Shamir Transcript** across Spartan + LogUp-GKR + WHIR (absorbing `WhirConfig`).

use crate::koala::{pack_fp4_slice, unpack_fp4_slice, Fp, Fp4};
use crate::r1cs::ConstraintSystem;
use crate::rng::{zeroize_fp, zeroize_fp4, ZkRng};
use crate::transcript::Transcript;
use crate::whir_opt::{optimize_whir_exact_wire, Regime, SecurityModel, WhirCandidate};
use crate::whir_pcs::{whir_commit, whir_prove_chained, whir_verify_chained, WhirConfig};
use std::thread;
use std::time::Instant;

pub const LOGUP_BOT_K: usize = 5;
const LOGUP_BOT_DEG: usize = LOGUP_BOT_K + 1; // degree 6
const LOGUP_UP_K: usize = 4;
const LOGUP_UP_DEG: usize = LOGUP_UP_K + 1; // degree 5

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

/// Exact deterministic layout of `poly_w` (`2^log_w` `Fp`s) partitioned into 256 chunks
/// with 6-pattern rotating-quarter placement (`(m + (m >> 2)) % 6` cycling all 6 pairs of
/// quarters) so `FinalPoly`, coset openings, WHIR internal sumchecks, and OOD achieve exact
/// full row rank over `F_{p^4}` on the `512` pure-random `f_last` columns!
#[derive(Clone, Debug)]
pub struct ZkPolyLayout {
    pub log_w: u32,
    pub n_w: usize,
    pub chunk_sz: usize,
    pub data_per_chunk: usize,
    pub num_priv: usize,
    pub t_len: usize,
    pub logup_blind_start: usize,
    pub sc1_mask_start: usize,
    pub log_c: usize,
    pub gkr_mask_starts: Vec<(usize, usize, usize)>, // (start_data_slot, m_layer, deg_layer)
    pub sc3_mask_start: usize,
    pub total_data_slots: usize,
    pub total_blind_slots: usize,
}

impl ZkPolyLayout {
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
        let mut cursor = sc1_mask_start + 4 * (1 + log_c * 3);

        let mut gkr_mask_starts = Vec::new();
        let mut m_cur = m_top;
        while m_cur < m_bot {
            gkr_mask_starts.push((cursor, m_cur, LOGUP_UP_DEG));
            cursor += 4 * (1 + m_cur * LOGUP_UP_DEG);
            m_cur += 2;
        }
        gkr_mask_starts.push((cursor, m_bot, LOGUP_BOT_DEG));
        cursor += 4 * (1 + m_bot * LOGUP_BOT_DEG);

        let sc3_mask_start = cursor;
        let mut log_w = 12u32;
        loop {
            let n_w = 1usize << log_w;
            let chunk_sz = n_w / 256;
            let data_per_chunk = if chunk_sz >= 64 { chunk_sz / 2 - 4 } else { chunk_sz / 2 };
            let total_data_slots = sc3_mask_start + 4 * (1 + (log_w as usize) * 2);
            if total_data_slots <= 256 * data_per_chunk {
                return Self {
                    log_w,
                    n_w,
                    chunk_sz,
                    data_per_chunk,
                    num_priv,
                    t_len,
                    logup_blind_start,
                    sc1_mask_start,
                    log_c,
                    gkr_mask_starts,
                    sc3_mask_start,
                    total_data_slots,
                    total_blind_slots: n_w - total_data_slots,
                };
            }
            log_w += 1;
        }
    }

    /// Deterministic 6-pattern rotating quarter selector `(d0, d1)` for chunk `m ∈ 0..256`:
    /// cycles across all C(4,2) = 6 quarter pairs using `(m + m / 4) % 6` so NO proper subset
    /// of coset residues can decouple from `FinalPoly` at ANY WHIR folding depth (`final_vars ∈ {6, 7}`)!
    #[inline]
    pub fn data_quarters(m: usize) -> (usize, usize) {
        match (m + (m >> 2)) % 6 {
            0 => (0, 1),
            1 => (1, 2),
            2 => (2, 3),
            3 => (0, 3),
            4 => (0, 2),
            _ => (1, 3),
        }
    }

    /// Map a logical data slot `slot ∈ 0..total_data_slots` to its physical index in `poly_w[0..n_w]`.
    /// Places `data_per_chunk / 2` slots into each of the two data quarters `(d0, d1)` of chunk `m`,
    /// leaving the remaining two quarters (`>= 2,048` consecutive slots) 100% pure OS-CSPRNG randoms!
    #[inline]
    pub fn slot_to_poly_idx(&self, slot: usize) -> usize {
        let m = slot / self.data_per_chunk;
        let off = slot % self.data_per_chunk;
        let q_sz = self.chunk_sz / 4;
        let half_data = self.data_per_chunk / 2;
        let (d0, d1) = Self::data_quarters(m);
        if off < half_data {
            m * self.chunk_sz + d0 * q_sz + off
        } else {
            m * self.chunk_sz + d1 * q_sz + (off - half_data)
        }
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
    a0: Fp4,
    coeffs: Vec<Fp4>, // length `m * deg`
}

impl Drop for CfsMask {
    fn drop(&mut self) {
        zeroize_fp4(std::slice::from_mut(&mut self.a0));
        zeroize_fp4(&mut self.coeffs);
    }
}

impl CfsMask {
    fn sample(m: usize, deg: usize, rng: &mut ZkRng) -> Self {
        let a0 = rng.next_fp4();
        let mut coeffs = Vec::with_capacity(m * deg);
        for _ in 0..(m * deg) {
            coeffs.push(rng.next_fp4());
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
    fn hypercube_sum(&self) -> Fp4 {
        let pow_m = Fp::TWO.pow(self.m as u64);
        let pow_m1 = Fp::TWO.pow((self.m - 1) as u64);
        let mut c_sum = Fp4::ZERO;
        for &c in &self.coeffs {
            c_sum += c;
        }
        self.a0.scale_fp(pow_m) + c_sum.scale_fp(pow_m1)
    }

    /// Exact evaluation `R(r_0, ..., r_{m-1})`.
    fn eval_at(&self, r: &[Fp4]) -> Fp4 {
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
    fn round_evals(&self, round_k: usize, bound_r: &[Fp4]) -> Vec<Fp4> {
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
            Fp4::ZERO
        } else {
            let mut s = Fp4::ZERO;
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
            let mut var_part = Fp4::ZERO;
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
fn cfs_mask_linear_terms(
    layout: &ZkPolyLayout,
    start_slot: usize,
    m: usize,
    deg: usize,
    r: &[Fp4],
    lam_sum: Fp4,
    lam_eval: Fp4,
) -> Vec<(usize, Fp4)> {
    let x1 = Fp4([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]);
    let x2 = Fp4([Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO]);
    let x3 = Fp4([Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE]);
    let basis = [Fp4::ONE, x1, x2, x3];

    let pow_m = Fp::TWO.pow(m as u64);
    let pow_m1 = Fp::TWO.pow((m - 1) as u64);

    let mut out = Vec::with_capacity(4 * (1 + m * deg));
    let mut push_fp4 = |slot_base: usize, w: Fp4| {
        for b in 0..4 {
            out.push((layout.slot_to_poly_idx(slot_base + b), w * basis[b]));
        }
    };

    // a0 weight
    push_fp4(start_slot, lam_sum.scale_fp(pow_m) + lam_eval);
    let mut slot = start_slot + 4;
    let sum_part = lam_sum.scale_fp(pow_m1);
    for i in 0..m {
        let mut rp = r[i];
        for _j in 0..deg {
            push_fp4(slot, sum_part + lam_eval * rp);
            slot += 4;
            rp *= r[i];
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

fn build_eq_table_serial(r: &[Fp4]) -> Vec<Fp4> {
    let m = r.len();
    let mut eq = Vec::with_capacity(1usize << m);
    eq.push(Fp4::ONE);
    for &ri in r {
        let one_m_r = Fp4::ONE - ri;
        let cur_len = eq.len();
        for i in 0..cur_len {
            let v = eq[i];
            eq[i] = v * one_m_r;
            eq.push(v * ri);
        }
    }
    eq
}

fn build_eq_table(r: &[Fp4]) -> Vec<Fp4> {
    let m = r.len();
    if m < 12 {
        return build_eq_table_serial(r);
    }
    let split = m / 2;
    let eq_lo = build_eq_table_serial(&r[..split]);
    let eq_hi = build_eq_table_serial(&r[split..]);
    let lo_len = eq_lo.len();
    let mut out = vec![Fp4::ZERO; 1usize << m];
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

#[inline]
fn eval_eq(a: &[Fp4], b: &[Fp4]) -> Fp4 {
    assert_eq!(a.len(), b.len());
    let mut acc = Fp4::ONE;
    for (&ai, &bi) in a.iter().zip(b.iter()) {
        acc *= (Fp4::ONE - ai) * (Fp4::ONE - bi) + ai * bi;
    }
    acc
}

fn mle_point_to_whir_pow_point(r: &[Fp4]) -> (Fp4, Vec<Fp4>) {
    let mut scale = Fp4::ONE;
    let mut u = Vec::with_capacity(r.len());
    for &ri in r {
        let omr = Fp4::ONE - ri;
        scale *= omr;
        u.push(ri * omr.inv());
    }
    (scale, u)
}

#[inline]
fn eval_deg2_012(g0: Fp4, g1: Fp4, g2: Fp4, alpha: Fp4) -> Fp4 {
    let one = Fp4::ONE;
    let two = Fp4::from_fp(Fp::TWO);
    let inv2 = Fp::INV_TWO;
    let a1 = alpha - one;
    let a2 = alpha - two;
    g0 * (a1 * a2).scale_fp(inv2) - g1 * (alpha * a2) + g2 * (alpha * a1).scale_fp(inv2)
}

#[inline]
fn eval_deg3_0123(g0: Fp4, g1: Fp4, g2: Fp4, g3: Fp4, alpha: Fp4) -> Fp4 {
    let f0 = Fp4::ZERO;
    let f1 = Fp4::ONE;
    let f2 = Fp4::from_fp(Fp::TWO);
    let f3 = Fp4::from_fp(Fp::new(3));
    let inv2 = Fp::INV_TWO;
    let inv6 = Fp::new(6).inv();

    let a0 = alpha - f0;
    let a1 = alpha - f1;
    let a2 = alpha - f2;
    let a3 = alpha - f3;

    let l0 = -(a1 * a2 * a3).scale_fp(inv6);
    let l1 = (a0 * a2 * a3).scale_fp(inv2);
    let l2 = -(a0 * a1 * a3).scale_fp(inv2);
    let l3 = (a0 * a1 * a2).scale_fp(inv6);
    g0 * l0 + g1 * l1 + g2 * l2 + g3 * l3
}

#[inline]
fn eval_deg_n<const N: usize>(g: &[Fp4; N], alpha: Fp4) -> Fp4 {
    let mut diff = [Fp4::ZERO; N];
    for i in 0..N {
        diff[i] = alpha - Fp4::from_fp(Fp::new(i as u32));
    }
    let mut pref = [Fp4::ONE; N];
    for i in 1..N {
        pref[i] = pref[i - 1] * diff[i - 1];
    }
    let mut suff = [Fp4::ONE; N];
    for i in (0..N - 1).rev() {
        suff[i] = suff[i + 1] * diff[i + 1];
    }
    let mut fact = [Fp::ONE; N];
    for i in 1..N {
        fact[i] = fact[i - 1] * Fp::new(i as u32);
    }
    let mut acc = Fp4::ZERO;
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
fn eval_frac_gate<const K: usize>(p: &[Fp4; K], q: &[Fp4; K]) -> (Fp4, Fp4) {
    let mut pref = [Fp4::ONE; K];
    for k in 1..K {
        pref[k] = pref[k - 1] * q[k - 1];
    }
    let prod_q = pref[K - 1] * q[K - 1];
    let mut suff = Fp4::ONE;
    let mut sum_p = Fp4::ZERO;
    for k in (0..K).rev() {
        sum_p += p[k] * (pref[k] * suff);
        suff *= q[k];
    }
    (sum_p, prod_q)
}

fn fold_fp4_vec(v: &[Fp4], r: Fp4) -> Vec<Fp4> {
    let half = v.len() / 2;
    let omr = Fp4::ONE - r;
    if half < 8192 {
        let mut out = Vec::with_capacity(half);
        for j in 0..half {
            out.push(omr * v[2 * j] + r * v[2 * j + 1]);
        }
        return out;
    }
    let mut out = vec![Fp4::ZERO; half];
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

/// 18-core CFS17 Zero-Knowledge Masked Degree-3 Sumcheck Prover for:
/// `sum_x (eq(tau, x) * (A(x)*B(x) - C(x)) + rho * R_mask(x)) = rho * S_R`!
fn prove_r1cs_zerocheck_zk(
    mut eq: Vec<Fp4>,
    mut az: Vec<Fp4>,
    mut bz: Vec<Fp4>,
    mut cz: Vec<Fp4>,
    mask: &CfsMask,
    rho: Fp4,
    s_mask: Fp4,
    tr: &mut Transcript,
) -> (Vec<Fp4>, Vec<Fp4>, Fp4, Fp4, Fp4, Fp4) {
    let m = eq.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * 3);
    let mut cur_sum = rho * s_mask;
    let nt = num_threads();

    for round_k in 0..m {
        let half = eq.len() / 2;
        let (mut g0, mut g1, mut g2, mut g3) = if half < 4096 {
            let (mut g0, mut g1, mut g2, mut g3) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
            for j in 0..half {
                let e0 = eq[2 * j]; let e1 = eq[2 * j + 1];
                let a0 = az[2 * j]; let a1 = az[2 * j + 1];
                let b0 = bz[2 * j]; let b1 = bz[2 * j + 1];
                let c0 = cz[2 * j]; let c1 = cz[2 * j + 1];
                g0 += e0 * (a0 * b0 - c0);
                g1 += e1 * (a1 * b1 - c1);
                let de = e1 - e0; let da = a1 - a0; let db = b1 - b0; let dc = c1 - c0;
                let e2 = e1 + de; let a2 = a1 + da; let b2 = b1 + db; let c2 = c1 + dc;
                g2 += e2 * (a2 * b2 - c2);
                let e3 = e2 + de; let a3 = a2 + da; let b3 = b2 + db; let c3 = c2 + dc;
                g3 += e3 * (a3 * b3 - c3);
            }
            (g0, g1, g2, g3)
        } else {
            let chunk = (half + nt - 1) / nt;
            let eq_r = &eq; let az_r = &az; let bz_r = &bz; let cz_r = &cz;
            thread::scope(|s| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        s.spawn(move || {
                            let (mut g0, mut g1, mut g2, mut g3) =
                                (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
                            for j in lo..hi {
                                let e0 = eq_r[2 * j]; let e1 = eq_r[2 * j + 1];
                                let a0 = az_r[2 * j]; let a1 = az_r[2 * j + 1];
                                let b0 = bz_r[2 * j]; let b1 = bz_r[2 * j + 1];
                                let c0 = cz_r[2 * j]; let c1 = cz_r[2 * j + 1];
                                g0 += e0 * (a0 * b0 - c0);
                                g1 += e1 * (a1 * b1 - c1);
                                let de = e1 - e0; let da = a1 - a0; let db = b1 - b0; let dc = c1 - c0;
                                let e2 = e1 + de; let a2 = a1 + da; let b2 = b1 + db; let c2 = c1 + dc;
                                g2 += e2 * (a2 * b2 - c2);
                                let e3 = e2 + de; let a3 = a2 + da; let b3 = b2 + db; let c3 = c2 + dc;
                                g3 += e3 * (a3 * b3 - c3);
                            }
                            (g0, g1, g2, g3)
                        })
                    })
                    .collect();
                let mut tot = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1; tot.2 += x.2; tot.3 += x.3;
                }
                tot
            })
        };

        let rm = mask.round_evals(round_k, &challenges);
        g0 += rho * rm[0];
        g1 += rho * rm[1];
        g2 += rho * rm[2];
        g3 += rho * rm[3];
        debug_assert_eq!(g0 + g1, cur_sum, "ZK R1CS zero-check sum invariant broken!");

        flat_polys.push(g0);
        flat_polys.push(g2);
        flat_polys.push(g3);
        tr.absorb_fp4(0x40, g0);
        tr.absorb_fp4(0x41, g2);
        tr.absorb_fp4(0x42, g3);
        let r = tr.challenge_fp4();
        challenges.push(r);
        cur_sum = eval_deg3_0123(g0, g1, g2, g3, r);

        eq = fold_fp4_vec(&eq, r);
        az = fold_fp4_vec(&az, r);
        bz = fold_fp4_vec(&bz, r);
        cz = fold_fp4_vec(&cz, r);
    }

    let v_mask = mask.eval_at(&challenges);
    (challenges, flat_polys, az[0], bz[0], cz[0], v_mask)
}

/// 18-core CFS17 Zero-Knowledge Masked `K`-ary LogUp-GKR Layer Sumcheck (`DEG = K + 1`)!
fn prove_frac_gkr_layer_zk<const K: usize, const DEG: usize, const N_PTS: usize>(
    mut eq: Vec<Fp4>,
    mut p: [Vec<Fp4>; K],
    mut q: [Vec<Fp4>; K],
    lam: Fp4,
    raw_target: Fp4,
    mask: &CfsMask,
    rho: Fp4,
    s_mask: Fp4,
    tr: &mut Transcript,
) -> (Vec<Fp4>, Vec<Fp4>, [Fp4; K], [Fp4; K], Fp4) {
    debug_assert_eq!(DEG, K + 1);
    debug_assert_eq!(N_PTS, DEG + 1);
    let m = eq.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * DEG);
    let mut cur_sum = raw_target + rho * s_mask;
    let nt = num_threads();

    let eval_range = |lo: usize, hi: usize, eq_r: &[Fp4], p_r: &[Vec<Fp4>; K], q_r: &[Vec<Fp4>; K]| -> [Fp4; N_PTS] {
        let mut g = [Fp4::ZERO; N_PTS];
        for j in lo..hi {
            let mut et = eq_r[2 * j];
            let de = eq_r[2 * j + 1] - et;
            let mut pt = [Fp4::ZERO; K];
            let mut dp = [Fp4::ZERO; K];
            let mut qt = [Fp4::ZERO; K];
            let mut dq = [Fp4::ZERO; K];
            for k in 0..K {
                pt[k] = p_r[k][2 * j];
                dp[k] = p_r[k][2 * j + 1] - pt[k];
                qt[k] = q_r[k][2 * j];
                dq[k] = q_r[k][2 * j + 1] - qt[k];
            }
            for t in 0..N_PTS {
                let (gp, gq) = eval_frac_gate::<K>(&pt, &qt);
                g[t] += et * (gp + lam * gq);
                if t + 1 < N_PTS {
                    et += de;
                    for k in 0..K {
                        pt[k] += dp[k];
                        qt[k] += dq[k];
                    }
                }
            }
        }
        g
    };

    for round_k in 0..m {
        let half = eq.len() / 2;
        let mut g = if half < 1024 {
            eval_range(0, half, &eq, &p, &q)
        } else {
            let chunk = (half + nt - 1) / nt;
            let (eq_r, p_r, q_r) = (&eq, &p, &q);
            thread::scope(|sc| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        sc.spawn(move || eval_range(lo, hi, eq_r, p_r, q_r))
                    })
                    .collect();
                let mut tot = [Fp4::ZERO; N_PTS];
                for hh in handles {
                    let x = hh.join().unwrap();
                    for idx in 0..N_PTS {
                        tot[idx] += x[idx];
                    }
                }
                tot
            })
        };
        let rm = mask.round_evals(round_k, &challenges);
        for t in 0..N_PTS {
            g[t] += rho * rm[t];
        }
        debug_assert_eq!(g[0] + g[1], cur_sum, "ZK LogUp-GKR sumcheck sum invariant broken!");

        flat_polys.push(g[0]);
        tr.absorb_fp4(0x60, g[0]);
        for t in 2..N_PTS {
            flat_polys.push(g[t]);
            tr.absorb_fp4(0x61, g[t]);
        }
        let r = tr.challenge_fp4();
        challenges.push(r);
        cur_sum = eval_deg_n::<N_PTS>(&g, r);

        eq = fold_fp4_vec(&eq, r);
        for k in 0..K {
            p[k] = fold_fp4_vec(&p[k], r);
            q[k] = fold_fp4_vec(&q[k], r);
        }
    }

    let vp = std::array::from_fn(|k| p[k][0]);
    let vq = std::array::from_fn(|k| q[k][0]);
    let v_mask = mask.eval_at(&challenges);
    (challenges, flat_polys, vp, vq, v_mask)
}

/// 18-core CFS17 Zero-Knowledge Masked Degree-2 Sumcheck Prover for:
/// `sum_y (M(y) * poly_w(y) + rho * R_sc3(y)) = target_sum + rho * S_R3`!
fn prove_linear_dot_sumcheck_zk(
    mut m_vec: Vec<Fp4>,
    poly_w: &[Fp],
    target_sum: Fp4,
    mask: &CfsMask,
    rho: Fp4,
    s_mask: Fp4,
    tr: &mut Transcript,
) -> (Vec<Fp4>, Vec<Fp4>, Fp4, Fp4) {
    let m = m_vec.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * 2);
    let mut cur_sum = target_sum + rho * s_mask;
    let nt = num_threads();

    // Round 0 directly on base-field `poly_w: &[Fp]`!
    let half0 = m_vec.len() / 2;
    let (mut g0, mut g1, mut g2) = if half0 < 4096 {
        let (mut g0, mut g1, mut g2) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
        for j in 0..half0 {
            let m0 = m_vec[2 * j]; let m1 = m_vec[2 * j + 1];
            let w0 = poly_w[2 * j]; let w1 = poly_w[2 * j + 1];
            g0 += m0.scale_fp(w0);
            g1 += m1.scale_fp(w1);
            g2 += ((m1 + m1) - m0).scale_fp((w1 + w1) - w0);
        }
        (g0, g1, g2)
    } else {
        let chunk = (half0 + nt - 1) / nt;
        let m_r = &m_vec;
        thread::scope(|s| {
            let handles: Vec<_> = (0..nt)
                .map(|t| {
                    let lo = t * chunk;
                    let hi = ((t + 1) * chunk).min(half0);
                    s.spawn(move || {
                        let (mut g0, mut g1, mut g2) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
                        for j in lo..hi {
                            let m0 = m_r[2 * j]; let m1 = m_r[2 * j + 1];
                            let w0 = poly_w[2 * j]; let w1 = poly_w[2 * j + 1];
                            g0 += m0.scale_fp(w0);
                            g1 += m1.scale_fp(w1);
                            g2 += ((m1 + m1) - m0).scale_fp((w1 + w1) - w0);
                        }
                        (g0, g1, g2)
                    })
                })
                .collect();
            let mut tot = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
            for h in handles {
                let x = h.join().unwrap();
                tot.0 += x.0; tot.1 += x.1; tot.2 += x.2;
            }
            tot
        })
    };
    let rm0 = mask.round_evals(0, &challenges);
    g0 += rho * rm0[0];
    g1 += rho * rm0[1];
    g2 += rho * rm0[2];
    debug_assert_eq!(g0 + g1, cur_sum, "ZK linear dot round 0 invariant broken!");
    flat_polys.push(g0);
    flat_polys.push(g2);
    tr.absorb_fp4(0x46, g0);
    tr.absorb_fp4(0x47, g2);
    let r0 = tr.challenge_fp4();
    challenges.push(r0);
    cur_sum = eval_deg2_012(g0, g1, g2, r0);

    m_vec = fold_fp4_vec(&m_vec, r0);
    let omr0 = Fp4::ONE - r0;
    let mut w_vec = vec![Fp4::ZERO; half0];
    if half0 < 8192 {
        for j in 0..half0 {
            w_vec[j] = omr0.scale_fp(poly_w[2 * j]) + r0.scale_fp(poly_w[2 * j + 1]);
        }
    } else {
        let chunk = (half0 + nt - 1) / nt;
        thread::scope(|s| {
            for (t, dst) in w_vec.chunks_mut(chunk).enumerate() {
                let start = t * chunk;
                s.spawn(move || {
                    for (off, d) in dst.iter_mut().enumerate() {
                        let j = start + off;
                        *d = omr0.scale_fp(poly_w[2 * j]) + r0.scale_fp(poly_w[2 * j + 1]);
                    }
                });
            }
        });
    }

    for round_k in 1..m {
        let half = m_vec.len() / 2;
        let (mut g0, mut g1, mut g2) = if half < 4096 {
            let (mut g0, mut g1, mut g2) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
            for j in 0..half {
                let m0 = m_vec[2 * j]; let m1 = m_vec[2 * j + 1];
                let w0 = w_vec[2 * j]; let w1 = w_vec[2 * j + 1];
                g0 += m0 * w0;
                g1 += m1 * w1;
                g2 += ((m1 + m1) - m0) * ((w1 + w1) - w0);
            }
            (g0, g1, g2)
        } else {
            let chunk = (half + nt - 1) / nt;
            let (m_r, w_r) = (&m_vec, &w_vec);
            thread::scope(|s| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        s.spawn(move || {
                            let (mut g0, mut g1, mut g2) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
                            for j in lo..hi {
                                let m0 = m_r[2 * j]; let m1 = m_r[2 * j + 1];
                                let w0 = w_r[2 * j]; let w1 = w_r[2 * j + 1];
                                g0 += m0 * w0;
                                g1 += m1 * w1;
                                g2 += ((m1 + m1) - m0) * ((w1 + w1) - w0);
                            }
                            (g0, g1, g2)
                        })
                    })
                    .collect();
                let mut tot = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1; tot.2 += x.2;
                }
                tot
            })
        };
        let rmk = mask.round_evals(round_k, &challenges);
        g0 += rho * rmk[0];
        g1 += rho * rmk[1];
        g2 += rho * rmk[2];
        debug_assert_eq!(g0 + g1, cur_sum, "ZK linear dot sumcheck invariant broken!");

        flat_polys.push(g0);
        flat_polys.push(g2);
        tr.absorb_fp4(0x46, g0);
        tr.absorb_fp4(0x47, g2);
        let r = tr.challenge_fp4();
        challenges.push(r);
        cur_sum = eval_deg2_012(g0, g1, g2, r);

        m_vec = fold_fp4_vec(&m_vec, r);
        w_vec = fold_fp4_vec(&w_vec, r);
    }

    let v_mask = mask.eval_at(&challenges);
    (challenges, flat_polys, w_vec[0], v_mask)
}

/// Prover helper: build dense `M_priv[0..N_w]` + `pub_total` across `ZkPolyLayout`, including
/// R1CS, LogUp lookups/tables, 20 cyclic LogUp blinding pairs, and all CFS17 mask checks (SC1 + GKR)!
fn build_batched_linear_query_zk(
    cs: &ConstraintSystem,
    layout: &ZkPolyLayout,
    pub_inputs: &[Fp],
    r_c: &[Fp4],
    r_bot: &[Fp4],
    beta: Fp4,
    gamma: Fp4,
    lam_abc: [Fp4; 3],
    lam_p: &[Fp4; LOGUP_BOT_K],
    lam_q: &[Fp4; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, &[Fp4], Fp4, Fp4)], // (start_slot, m, deg, r, lam_sum, lam_eval)
) -> (Vec<Fp4>, Fp4) {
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
        let mut m_priv = vec![Fp4::ZERO; n_w];
        let mut pub_tot = Fp4::ZERO;
        let mut pub_extra = Fp4::ZERO;
        let mut add_lc_weighted = |lc: &crate::r1cs::LinearComb, w_coeff: Fp4| {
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
            pub_extra += lqe * (beta - Fp4::from_fp(Fp::new(q.table_id)));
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
        let partials: Vec<(Vec<Fp4>, Fp4)> = thread::scope(|s| {
            let handles: Vec<_> = (0..workers)
                .map(|w| {
                    let c_lo = w * c_chunk;
                    let c_hi = ((w + 1) * c_chunk).min(cs.constraints.len());
                    let l_lo = w * l_chunk;
                    let l_hi = ((w + 1) * l_chunk).min(l_len);
                    s.spawn(move || {
                        let mut lm = vec![Fp4::ZERO; n_w];
                        let mut l_pub = Fp4::ZERO;
                        let mut l_pub_extra = Fp4::ZERO;
                        let mut add_lc = |lc: &crate::r1cs::LinearComb, w_coeff: Fp4| {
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
                            l_pub_extra += lqe * (beta - Fp4::from_fp(Fp::new(q.table_id)));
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
        let tid_fp4 = Fp4::from_fp(Fp::new(tab.id));
        for row in &tab.rows {
            let idx = l_len + flat_t;
            let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
            let e = eq_b[j];
            let mut t_val = tid_fp4;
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
    for &(start_slot, m, deg, r, lam_sum, lam_eval) in mask_checks {
        for (p_idx, coeff) in cfs_mask_linear_terms(layout, start_slot, m, deg, r, lam_sum, lam_eval) {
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
    r_c: &[Fp4],
    r_bot: &[Fp4],
    r_w: &[Fp4],
    beta: Fp4,
    gamma: Fp4,
    lam_abc: [Fp4; 3],
    lam_p: &[Fp4; LOGUP_BOT_K],
    lam_q: &[Fp4; LOGUP_BOT_K],
    mask_checks: &[(usize, usize, usize, &[Fp4], Fp4, Fp4)],
) -> (Fp4, Fp4) {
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
                    let mut lm = Fp4::ZERO;
                    let mut lpub = Fp4::ZERO;
                    let mut lpub_extra = Fp4::ZERO;
                    let mut eval_lc_dot = |lc: &crate::r1cs::LinearComb, w_coeff: Fp4| {
                        let mut priv_acc = Fp4::ZERO;
                        let mut pub_acc = Fp4::ZERO;
                        for &(var, c_fp) in &lc.terms {
                            if var == 0 {
                                pub_acc += Fp4::from_fp(c_fp);
                            } else if var <= num_pub {
                                pub_acc += Fp4::from_fp(c_fp * pub_inputs[var - 1]);
                            } else {
                                let p_idx = layout.slot_to_poly_idx(var - (1 + num_pub));
                                priv_acc += eq_w_r[p_idx].scale_fp(c_fp);
                            }
                        }
                        if priv_acc != Fp4::ZERO {
                            lm += w_coeff * priv_acc;
                        }
                        if pub_acc != Fp4::ZERO {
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
                        lpub_extra += lqe * (beta - Fp4::from_fp(Fp::new(q.table_id)));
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
        let mut tot = (Fp4::ZERO, Fp4::ZERO);
        for h in handles {
            let x = h.join().unwrap();
            tot.0 += x.0;
            tot.1 += x.1;
        }
        tot
    });

    // Public table rows
    for (tab, &start_t) in cs.tables.iter().zip(tab_starts.iter()) {
        let tid_fp4 = Fp4::from_fp(Fp::new(tab.id));
        let rows = &tab.rows;
        if rows.len() < 2048 {
            for (local_i, row) in rows.iter().enumerate() {
                let flat_t = start_t + local_i;
                let idx = l_len + flat_t;
                let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                let e = eq_b[j];
                let mut t_val = tid_fp4;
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
                            let mut lm = Fp4::ZERO;
                            let mut lpub = Fp4::ZERO;
                            for local_i in lo..hi {
                                let flat_t = start_t + local_i;
                                let idx = l_len + flat_t;
                                let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
                                let e = eq_b_r[j];
                                let mut t_val = tid_fp4;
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
                let mut tot = (Fp4::ZERO, Fp4::ZERO);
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
    for &(start_slot, m, deg, r, lam_sum, lam_eval) in mask_checks {
        for (p_idx, coeff) in cfs_mask_linear_terms(layout, start_slot, m, deg, r, lam_sum, lam_eval) {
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

    // Sample CFS17 separable masks for SC1, every LogUp-GKR layer, and SC3 — commit all inside `poly_w`!
    let mask_sc1 = CfsMask::sample(layout.log_c, 3, &mut rng);
    mask_sc1.write_to_poly(&mut poly_w, &layout, layout.sc1_mask_start);

    let mut mask_gkr: Vec<CfsMask> = Vec::with_capacity(layout.gkr_mask_starts.len());
    for &(start_slot, m_l, deg_l) in &layout.gkr_mask_starts {
        let mk = CfsMask::sample(m_l, deg_l, &mut rng);
        mk.write_to_poly(&mut poly_w, &layout, start_slot);
        mask_gkr.push(mk);
    }

    let mask_sc3 = CfsMask::sample(layout.log_w as usize, 2, &mut rng);
    mask_sc3.write_to_poly(&mut poly_w, &layout, layout.sc3_mask_start);

    // 1. Commit to ZK-blinded `poly_w` via Streaming Single-Poly WHIR Merkle Tree (zero 537 MB buffer!)
    let (tree_w, root_w) = whir_commit(cfg, &poly_w);

    let mut tr = Transcript::new(b"bip32-pq-zkp:zk-spartan-whir-gkr:v5");
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    // 2. Squeeze LogUp challenges `beta, gamma`, build bottom 5-ary fraction lanes `(bot_p, bot_q)`!
    let beta = tr.challenge_fp4();
    let gamma = tr.challenge_fp4();

    let mut raw_d = vec![Fp4::ONE; l_len + t_len];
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
                        let mut f_val = Fp4::from_fp(Fp::new(q.table_id));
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
            let mut f_val = Fp4::from_fp(Fp::new(q.table_id));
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
        let tid = Fp4::from_fp(Fp::new(tab.id));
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

    let mut bot_p: [Vec<Fp4>; LOGUP_BOT_K] = std::array::from_fn(|_| vec![Fp4::ZERO; n_bot]);
    let mut bot_q: [Vec<Fp4>; LOGUP_BOT_K] = std::array::from_fn(|_| vec![Fp4::ONE; n_bot]);
    for idx in 0..l_len {
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        bot_p[k][j] = Fp4::ONE;
        bot_q[k][j] = raw_d[idx];
    }
    for t_i in 0..t_len {
        let idx = l_len + t_i;
        let (j, k) = real_entry_to_bucket_lane(idx, n_bot);
        bot_p[k][j] = -Fp4::from_fp(mults[t_i]);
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
            let m_val = Fp4::from_fp(m_fp);
            let q_val = beta - Fp4::from_fp(r_fp);
            bot_p[k][j_pos] = m_val;
            bot_q[k][j_pos] = q_val;
            bot_p[k][j_neg] = -m_val;
            bot_q[k][j_neg] = q_val;
        }
    }

    // Build 5-ary -> 4-ary GKR fraction tree bottom-up!
    let mut gkr_layers: Vec<(Vec<Fp4>, Vec<Fp4>)> = Vec::new();
    {
        let mut p0 = vec![Fp4::ZERO; n_bot];
        let mut q0 = vec![Fp4::ONE; n_bot];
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
        let mut np = vec![Fp4::ZERO; next_len];
        let mut nq = vec![Fp4::ONE; next_len];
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

    // 3. Zero-Knowledge Masked Sumcheck 1 (R1CS Zero-Check)!
    let tau_c: Vec<Fp4> = (0..layout.log_c).map(|_| tr.challenge_fp4()).collect();
    let s_r1 = mask_sc1.hypercube_sum();
    tr.absorb_fp4(0x48, s_r1);
    let rho_1 = tr.challenge_fp4();

    let eq_c = build_eq_table(&tau_c);
    let mut az = vec![Fp4::ZERO; n_c];
    let mut bz = vec![Fp4::ZERO; n_c];
    let mut cz = vec![Fp4::ZERO; n_c];
    let c_len = cs.constraints.len();
    if c_len >= 4096 {
        let c_chunk = (c_len + nt - 1) / nt;
        let z_ref = &cs.z;
        let cons_ref = &cs.constraints;
        thread::scope(|sc| {
            for (t, ((ac, bc), cc)) in az[..c_len]
                .chunks_mut(c_chunk)
                .zip(bz[..c_len].chunks_mut(c_chunk))
                .zip(cz[..c_len].chunks_mut(c_chunk))
                .enumerate()
            {
                let start = t * c_chunk;
                sc.spawn(move || {
                    for off in 0..ac.len() {
                        let (ref a, ref b, ref c) = cons_ref[start + off];
                        ac[off] = Fp4::from_fp(a.eval(z_ref));
                        bc[off] = Fp4::from_fp(b.eval(z_ref));
                        cc[off] = Fp4::from_fp(c.eval(z_ref));
                    }
                });
            }
        });
    } else {
        for (i, (a, b, c)) in cs.constraints.iter().enumerate() {
            az[i] = Fp4::from_fp(a.eval(&cs.z));
            bz[i] = Fp4::from_fp(b.eval(&cs.z));
            cz[i] = Fp4::from_fp(c.eval(&cs.z));
        }
    }
    let (r_c, sc1_polys, v_a, v_b, v_c, v_r1) =
        prove_r1cs_zerocheck_zk(eq_c, az, bz, cz, &mask_sc1, rho_1, s_r1, &mut tr);
    tr.absorb_fp4(0x50, v_a);
    tr.absorb_fp4(0x51, v_b);
    tr.absorb_fp4(0x52, v_c);
    tr.absorb_fp4(0x53, v_r1);

    // 4. Zero-Knowledge Masked 4-ary + 5-ary LogUp-GKR Proof!
    let mut gkr_flat: Vec<Fp4> = Vec::with_capacity(600);
    let (top_p, top_q) = gkr_layers.last().unwrap();
    debug_assert_eq!(top_p.len(), n_top);
    #[cfg(debug_assertions)]
    {
        let mut frac_sum = Fp4::ZERO;
        for i in 0..n_top {
            assert_ne!(top_q[i], Fp4::ZERO, "LogUp-GKR top denominator is zero!");
            frac_sum += top_p[i] * top_q[i].inv();
        }
        assert_eq!(frac_sum, Fp4::ZERO, "LogUp-GKR top fractional sum != 0!");
    }
    gkr_flat.extend_from_slice(top_p);
    gkr_flat.extend_from_slice(top_q);
    for &v in top_p {
        tr.absorb_fp4(0x58, v);
    }
    for &v in top_q {
        tr.absorb_fp4(0x59, v);
    }

    let mut r_cur: Vec<Fp4> = (0..m_top).map(|_| tr.challenge_fp4()).collect();
    let eq_top = build_eq_table(&r_cur);
    let mut claim_p = Fp4::ZERO;
    let mut claim_q = Fp4::ZERO;
    for i in 0..n_top {
        claim_p += top_p[i] * eq_top[i];
        claim_q += top_q[i] * eq_top[i];
    }

    let mut gkr_mask_records: Vec<(Vec<Fp4>, Fp4, Fp4)> = Vec::with_capacity(mask_gkr.len());
    let num_up_layers = gkr_layers.len() - 1;
    let mut gkr_mask_idx = 0usize;
    for layer_idx in (1..gkr_layers.len()).rev() {
        let (child_p, child_q) = &gkr_layers[layer_idx - 1];
        let out_len = child_p.len() / LOGUP_UP_K;
        let mut cp: [Vec<Fp4>; LOGUP_UP_K] = std::array::from_fn(|_| vec![Fp4::ZERO; out_len]);
        let mut cq: [Vec<Fp4>; LOGUP_UP_K] = std::array::from_fn(|_| vec![Fp4::ZERO; out_len]);
        for j in 0..out_len {
            for k in 0..LOGUP_UP_K {
                cp[k][j] = child_p[4 * j + k];
                cq[k][j] = child_q[4 * j + k];
            }
        }
        let lam = tr.challenge_fp4();
        let mk = &mask_gkr[gkr_mask_idx];
        let s_mk = mk.hypercube_sum();
        gkr_flat.push(s_mk);
        tr.absorb_fp4(0x5A, s_mk);
        let rho_mk = tr.challenge_fp4();

        let eq_cur = build_eq_table(&r_cur);
        let (r_next, sc_polys, vp, vq, v_mk) =
            prove_frac_gkr_layer_zk::<LOGUP_UP_K, LOGUP_UP_DEG, { LOGUP_UP_DEG + 1 }>(
                eq_cur, cp, cq, lam, claim_p + lam * claim_q, mk, rho_mk, s_mk, &mut tr,
            );
        gkr_flat.extend_from_slice(&sc_polys);
        gkr_flat.extend_from_slice(&vp);
        gkr_flat.extend_from_slice(&vq);
        gkr_flat.push(v_mk);
        for k in 0..LOGUP_UP_K {
            tr.absorb_fp4(0x62, vp[k]);
            tr.absorb_fp4(0x63, vq[k]);
        }
        tr.absorb_fp4(0x66, v_mk);
        gkr_mask_records.push((r_next.clone(), s_mk, v_mk));
        gkr_mask_idx += 1;

        let u0 = tr.challenge_fp4();
        let u1 = tr.challenge_fp4();
        let o0 = Fp4::ONE - u0;
        let o1 = Fp4::ONE - u1;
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

    // Bottom 5-ary GKR layer (CFS17 masked!)
    let lam_bot = tr.challenge_fp4();
    let mk_bot = &mask_gkr[gkr_mask_idx];
    let s_mk_bot = mk_bot.hypercube_sum();
    gkr_flat.push(s_mk_bot);
    tr.absorb_fp4(0x5A, s_mk_bot);
    let rho_bot = tr.challenge_fp4();

    let eq_bot_cur = build_eq_table(&r_cur);
    let (r_bot, bot_sc_polys, vp_bot, vq_bot, v_mk_bot) =
        prove_frac_gkr_layer_zk::<LOGUP_BOT_K, LOGUP_BOT_DEG, { LOGUP_BOT_DEG + 1 }>(
            eq_bot_cur, bot_p, bot_q, lam_bot, claim_p + lam_bot * claim_q, mk_bot, rho_bot, s_mk_bot, &mut tr,
        );
    gkr_flat.extend_from_slice(&bot_sc_polys);
    gkr_flat.extend_from_slice(&vp_bot);
    gkr_flat.extend_from_slice(&vq_bot);
    gkr_flat.push(v_mk_bot);
    for k in 0..LOGUP_BOT_K {
        tr.absorb_fp4(0x64, vp_bot[k]);
        tr.absorb_fp4(0x65, vq_bot[k]);
    }
    tr.absorb_fp4(0x66, v_mk_bot);
    gkr_mask_records.push((r_bot.clone(), s_mk_bot, v_mk_bot));

    // 5. Zero-Knowledge Masked Sumcheck 3: Batched Linear Reduction over ZK-blinded `poly_w`!
    let lam_abc = [tr.challenge_fp4(), tr.challenge_fp4(), tr.challenge_fp4()];
    let lam_p: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let lam_q: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());

    // Batch all CFS17 mask sum & eval checks (SC1 + all GKR layers) into Sumcheck 3!
    let lam_sc1_s = tr.challenge_fp4();
    let lam_sc1_e = tr.challenge_fp4();
    let mut gkr_lams = Vec::with_capacity(gkr_mask_records.len());
    for _ in 0..gkr_mask_records.len() {
        gkr_lams.push((tr.challenge_fp4(), tr.challenge_fp4()));
    }
    let mut mask_checks: Vec<(usize, usize, usize, &[Fp4], Fp4, Fp4)> =
        Vec::with_capacity(1 + gkr_mask_records.len());
    mask_checks.push((layout.sc1_mask_start, layout.log_c, 3, &r_c, lam_sc1_s, lam_sc1_e));
    for (idx, &(start_slot, m_l, deg_l)) in layout.gkr_mask_starts.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        mask_checks.push((start_slot, m_l, deg_l, &gkr_mask_records[idx].0, ls, le));
    }

    let (m_priv, pub_total) = build_batched_linear_query_zk(
        cs, &layout, pub_inputs, &r_c, &r_bot, beta, gamma, lam_abc, &lam_p, &lam_q, &mask_checks,
    );
    let mut target_lin = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total
        + lam_sc1_s * s_r1 + lam_sc1_e * v_r1;
    for k in 0..LOGUP_BOT_K {
        target_lin += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    for (idx, &(_, s_mk, v_mk)) in gkr_mask_records.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        target_lin += ls * s_mk + le * v_mk;
    }

    let s_r3 = mask_sc3.hypercube_sum();
    tr.absorb_fp4(0x49, s_r3);
    let rho_3 = tr.challenge_fp4();
    let (r_w, sc3_polys, v_w, v_r3) =
        prove_linear_dot_sumcheck_zk(m_priv, &poly_w, target_lin, &mask_sc3, rho_3, s_r3, &mut tr);
    tr.absorb_fp4(0x56, v_w);
    tr.absorb_fp4(0x57, v_r3);

    // 6. ONE Chained Single-Poly WHIR Opening Proof for BOTH `poly_w(r_w)` AND `R_sc3` sum/eval!
    let (scale_w, u_w) = mle_point_to_whir_pow_point(&r_w);
    let claim_whir_w = v_w * scale_w.inv();

    let beta_r3 = tr.challenge_fp4();
    let extra_terms = cfs_mask_linear_terms(
        &layout, layout.sc3_mask_start, layout.log_w as usize, 2, &r_w, Fp4::ONE, beta_r3,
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
    pack_fp4_slice(&[s_r1], &mut out);
    pack_fp4_slice(&sc1_polys, &mut out);
    pack_fp4_slice(&[v_a, v_b, v_c, v_r1], &mut out);
    let sc1_bytes = out.len() - sc1_start;

    let gkr_start = out.len();
    pack_fp4_slice(&gkr_flat, &mut out);
    let gkr_bytes = out.len() - gkr_start;

    let sc3_start = out.len();
    pack_fp4_slice(&[s_r3], &mut out);
    pack_fp4_slice(&sc3_polys, &mut out);
    pack_fp4_slice(&[v_w, v_r3], &mut out);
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
    let take_fp4 = |p: &mut usize, cnt: usize| -> Result<Vec<Fp4>, &'static str> {
        let (v, used) = unpack_fp4_slice(&proof[*p..], cnt).ok_or("spartan: bad packed fp4")?;
        *p += used;
        Ok(v)
    };

    let mut root_w = [0u8; 32];
    root_w[0..cfg.digest_bytes].copy_from_slice(take_bytes(&mut pos, cfg.digest_bytes)?);

    let mut tr = Transcript::new(b"bip32-pq-zkp:zk-spartan-whir-gkr:v5");
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    let beta = tr.challenge_fp4();
    let gamma = tr.challenge_fp4();

    // 1. Verify Zero-Knowledge Masked Sumcheck 1 (R1CS Zero-Check)
    let tau_c: Vec<Fp4> = (0..layout.log_c).map(|_| tr.challenge_fp4()).collect();
    let s_r1 = take_fp4(&mut pos, 1)?[0];
    tr.absorb_fp4(0x48, s_r1);
    let rho_1 = tr.challenge_fp4();

    let sc1 = take_fp4(&mut pos, layout.log_c * 3)?;
    let mut r_c = Vec::with_capacity(layout.log_c);
    let mut sum1 = rho_1 * s_r1;
    for ch in sc1.chunks_exact(3) {
        let (g0, g2, g3) = (ch[0], ch[1], ch[2]);
        let g1 = sum1 - g0;
        tr.absorb_fp4(0x40, g0);
        tr.absorb_fp4(0x41, g2);
        tr.absorb_fp4(0x42, g3);
        let r = tr.challenge_fp4();
        r_c.push(r);
        sum1 = eval_deg3_0123(g0, g1, g2, g3, r);
    }
    let v_abcr = take_fp4(&mut pos, 4)?;
    let (v_a, v_b, v_c, v_r1) = (v_abcr[0], v_abcr[1], v_abcr[2], v_abcr[3]);
    if eval_eq(&tau_c, &r_c) * (v_a * v_b - v_c) + rho_1 * v_r1 != sum1 {
        return Err("spartan: R1CS zero-check final evaluation failed");
    }
    tr.absorb_fp4(0x50, v_a);
    tr.absorb_fp4(0x51, v_b);
    tr.absorb_fp4(0x52, v_c);
    tr.absorb_fp4(0x53, v_r1);

    // 2. Verify Zero-Knowledge Masked 4-ary + 5-ary LogUp-GKR Tree!
    let mut expected_gkr_elems = 2 * n_top;
    let mut m_iter = m_top;
    while m_iter < m_bot {
        expected_gkr_elems += 1 + m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K + 1;
        m_iter += 2;
    }
    expected_gkr_elems += 1 + m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K + 1;

    let gkr_flat = take_fp4(&mut pos, expected_gkr_elems)?;
    let mut gp = 0usize;

    let top_p = &gkr_flat[gp..gp + n_top];
    gp += n_top;
    let top_q = &gkr_flat[gp..gp + n_top];
    gp += n_top;

    let mut frac_sum = Fp4::ZERO;
    for i in 0..n_top {
        if top_q[i] == Fp4::ZERO {
            return Err("spartan: LogUp-GKR zero top denominator");
        }
        frac_sum += top_p[i] * top_q[i].inv();
    }
    if frac_sum != Fp4::ZERO {
        return Err("spartan: LogUp-GKR top fractional sum != 0");
    }
    for &v in top_p {
        tr.absorb_fp4(0x58, v);
    }
    for &v in top_q {
        tr.absorb_fp4(0x59, v);
    }

    let mut r_cur: Vec<Fp4> = (0..m_top).map(|_| tr.challenge_fp4()).collect();
    let eq_top = build_eq_table(&r_cur);
    let mut claim_p = Fp4::ZERO;
    let mut claim_q = Fp4::ZERO;
    for i in 0..n_top {
        claim_p += top_p[i] * eq_top[i];
        claim_q += top_q[i] * eq_top[i];
    }

    let mut gkr_mask_records: Vec<(Vec<Fp4>, Fp4, Fp4)> = Vec::with_capacity(layout.gkr_mask_starts.len());
    let mut m_cur = m_top;
    while m_cur < m_bot {
        let lam = tr.challenge_fp4();
        let s_mk = gkr_flat[gp];
        gp += 1;
        tr.absorb_fp4(0x5A, s_mk);
        let rho_mk = tr.challenge_fp4();

        let sc_slice = &gkr_flat[gp..gp + m_cur * LOGUP_UP_DEG];
        gp += m_cur * LOGUP_UP_DEG;
        let mut r_next = Vec::with_capacity(m_cur);
        let mut run_sum = claim_p + lam * claim_q + rho_mk * s_mk;
        for ch in sc_slice.chunks_exact(LOGUP_UP_DEG) {
            let mut g = [Fp4::ZERO; LOGUP_UP_DEG + 1];
            g[0] = ch[0];
            g[1] = run_sum - g[0];
            tr.absorb_fp4(0x60, g[0]);
            for t in 2..=LOGUP_UP_DEG {
                g[t] = ch[t - 1];
                tr.absorb_fp4(0x61, g[t]);
            }
            let r = tr.challenge_fp4();
            r_next.push(r);
            run_sum = eval_deg_n::<{ LOGUP_UP_DEG + 1 }>(&g, r);
        }
        let vp: [Fp4; LOGUP_UP_K] = gkr_flat[gp..gp + LOGUP_UP_K].try_into().unwrap();
        gp += LOGUP_UP_K;
        let vq: [Fp4; LOGUP_UP_K] = gkr_flat[gp..gp + LOGUP_UP_K].try_into().unwrap();
        gp += LOGUP_UP_K;
        let v_mk = gkr_flat[gp];
        gp += 1;

        let (gp_val, gq_val) = eval_frac_gate::<LOGUP_UP_K>(&vp, &vq);
        if eval_eq(&r_cur, &r_next) * (gp_val + lam * gq_val) + rho_mk * v_mk != run_sum {
            return Err("spartan: LogUp-GKR 4-ary layer check failed");
        }
        for k in 0..LOGUP_UP_K {
            tr.absorb_fp4(0x62, vp[k]);
            tr.absorb_fp4(0x63, vq[k]);
        }
        tr.absorb_fp4(0x66, v_mk);
        gkr_mask_records.push((r_next.clone(), s_mk, v_mk));

        let u0 = tr.challenge_fp4();
        let u1 = tr.challenge_fp4();
        let o0 = Fp4::ONE - u0;
        let o1 = Fp4::ONE - u1;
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
    let lam_bot = tr.challenge_fp4();
    let s_mk_bot = gkr_flat[gp];
    gp += 1;
    tr.absorb_fp4(0x5A, s_mk_bot);
    let rho_bot = tr.challenge_fp4();

    let bot_sc = &gkr_flat[gp..gp + m_bot * LOGUP_BOT_DEG];
    gp += m_bot * LOGUP_BOT_DEG;
    let mut r_bot = Vec::with_capacity(m_bot);
    let mut run_bot = claim_p + lam_bot * claim_q + rho_bot * s_mk_bot;
    for ch in bot_sc.chunks_exact(LOGUP_BOT_DEG) {
        let mut g = [Fp4::ZERO; LOGUP_BOT_DEG + 1];
        g[0] = ch[0];
        g[1] = run_bot - g[0];
        tr.absorb_fp4(0x60, g[0]);
        for t in 2..=LOGUP_BOT_DEG {
            g[t] = ch[t - 1];
            tr.absorb_fp4(0x61, g[t]);
        }
        let r = tr.challenge_fp4();
        r_bot.push(r);
        run_bot = eval_deg_n::<{ LOGUP_BOT_DEG + 1 }>(&g, r);
    }
    let vp_bot: [Fp4; LOGUP_BOT_K] = gkr_flat[gp..gp + LOGUP_BOT_K].try_into().unwrap();
    gp += LOGUP_BOT_K;
    let vq_bot: [Fp4; LOGUP_BOT_K] = gkr_flat[gp..gp + LOGUP_BOT_K].try_into().unwrap();
    gp += LOGUP_BOT_K;
    let v_mk_bot = gkr_flat[gp];
    gp += 1;
    debug_assert_eq!(gp, gkr_flat.len());

    let (gp_bot, gq_bot) = eval_frac_gate::<LOGUP_BOT_K>(&vp_bot, &vq_bot);
    if eval_eq(&r_cur, &r_bot) * (gp_bot + lam_bot * gq_bot) + rho_bot * v_mk_bot != run_bot {
        return Err("spartan: LogUp-GKR 5-ary bottom layer check failed");
    }
    for k in 0..LOGUP_BOT_K {
        tr.absorb_fp4(0x64, vp_bot[k]);
        tr.absorb_fp4(0x65, vq_bot[k]);
    }
    tr.absorb_fp4(0x66, v_mk_bot);
    gkr_mask_records.push((r_bot.clone(), s_mk_bot, v_mk_bot));

    // 3. Replay Zero-Knowledge Masked Sumcheck 3 transcript -> `r_w`, then run 18-core zero-alloc pass!
    let lam_abc = [tr.challenge_fp4(), tr.challenge_fp4(), tr.challenge_fp4()];
    let lam_p: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let lam_q: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let lam_sc1_s = tr.challenge_fp4();
    let lam_sc1_e = tr.challenge_fp4();
    let mut gkr_lams = Vec::with_capacity(gkr_mask_records.len());
    for _ in 0..gkr_mask_records.len() {
        gkr_lams.push((tr.challenge_fp4(), tr.challenge_fp4()));
    }

    let s_r3 = take_fp4(&mut pos, 1)?[0];
    tr.absorb_fp4(0x49, s_r3);
    let rho_3 = tr.challenge_fp4();

    let log_w = layout.log_w as usize;
    let sc3 = take_fp4(&mut pos, log_w * 2)?;
    let mut r_w = Vec::with_capacity(log_w);
    for ch in sc3.chunks_exact(2) {
        let (g0, g2) = (ch[0], ch[1]);
        tr.absorb_fp4(0x46, g0);
        tr.absorb_fp4(0x47, g2);
        r_w.push(tr.challenge_fp4());
    }
    let vw_vr3 = take_fp4(&mut pos, 2)?;
    let (v_w, v_r3) = (vw_vr3[0], vw_vr3[1]);
    tr.absorb_fp4(0x56, v_w);
    tr.absorb_fp4(0x57, v_r3);

    let mut mask_checks: Vec<(usize, usize, usize, &[Fp4], Fp4, Fp4)> =
        Vec::with_capacity(1 + gkr_mask_records.len());
    mask_checks.push((layout.sc1_mask_start, layout.log_c, 3, &r_c, lam_sc1_s, lam_sc1_e));
    for (idx, &(start_slot, m_l, deg_l)) in layout.gkr_mask_starts.iter().enumerate() {
        let (ls, le) = gkr_lams[idx];
        mask_checks.push((start_slot, m_l, deg_l, &gkr_mask_records[idx].0, ls, le));
    }

    let (m_at_rw, pub_total) = eval_batched_linear_at_rw_par_zk(
        cs, &layout, pub_inputs, &r_c, &r_bot, &r_w, beta, gamma, lam_abc, &lam_p, &lam_q, &mask_checks,
    );

    let mut sum3 = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total
        + lam_sc1_s * s_r1 + lam_sc1_e * v_r1 + rho_3 * s_r3;
    for k in 0..LOGUP_BOT_K {
        sum3 += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    for (idx, &(_, s_mk, v_mk)) in gkr_mask_records.iter().enumerate() {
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
    let beta_r3 = tr.challenge_fp4();
    let extra_terms = cfs_mask_linear_terms(
        &layout, layout.sc3_mask_start, layout.log_w as usize, 2, &r_w, Fp4::ONE, beta_r3,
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

/// Exact linear-algebraic Zero-Knowledge Joint-Rank Simulator Verification over `F_{p^4}`!
///
/// Builds the EXACT joint leakage matrix `M_blind ∈ F_{p^4}^{R × B}` for the tightest (final)
/// WHIR round of `cfg` restricted strictly to the `B` independently blinded `Fp4` coordinates of
/// `f_last` under our 6-pattern rotating-quarter `log_w = 20` layout (supporting ANY folding
/// depth `K_prev >= 2`, whether 2-round or 3-round, fast Apple Silicon or slow x86_64!),
/// including ALL four revealed channels:
///   1. `FinalPoly[0..2^final_vars]` (sent in the clear)
///   2. All `q_last * (2^k_last - 1)` orthogonal coset sub-polynomial openings beyond `FinalPoly`
///   3. All `2 * k_last` WHIR internal folding sumcheck round evaluations `(g_t(0), g_t(2))`
///   4. All `ood_samples` out-of-domain evaluations `f_last(z_ood)` (`z_ood ∈ F_{p^4} \ F_p`)
///
/// Performs exact Gaussian elimination over `F_{p^4}` (directly on `M_blind` when `B <= 600`, or
/// via a sound right-projection `A = M_blind * P ∈ F_{p^4}^{R × R}` since `rank(M*P) <= rank(M) <= R`
/// guarantees ZERO false positives!) and asserts **`rank == R`** (surjectivity onto `F_{p^4}^R`,
/// proving the joint distribution of all revealed WHIR transcripts is statistically uniform and
/// independent of the private witness!).
pub fn verify_whir_zk_joint_rank(cfg: &WhirConfig) -> (usize, usize) {
    assert_eq!(cfg.num_vars, 20, "joint-rank verifier targets log_w = 20 rotating-quarter layout");
    let total_folded: u32 = cfg.fold_ks.iter().sum();
    let final_vars = cfg.num_vars - total_folded;
    let k_last = *cfg.fold_ks.last().unwrap() as usize;
    let k_prev = (total_folded as usize) - k_last;
    assert!(
        k_prev >= 2,
        "expected K_prev >= 2 so each blinded f_last coord aggregates >= 4 independent Fp blinds (spanning F_p4)"
    );
    let q_last = *cfg.queries.last().unwrap();
    let k_coset = 1usize << k_last;
    let n_final = 1usize << final_vars;
    let n_last = n_final * k_coset; // total `f_last` coefficients (`2^(20 - K_prev)`)
    assert_eq!(n_last, 1usize << (20 - k_prev));

    // Identify every `f_last` coefficient `c ∈ 0..n_last` whose source slice
    // `poly_w[c * 2^k_prev .. (c + 1) * 2^k_prev)` contains >= 4 independent pure-random `Fp`s
    // (spanning `F_{p^4}` over `F_p`, hence masking `f_last[c]` with an independent `Uniform(F_{p^4})`):
    let mut blind_col: Vec<Option<usize>> = vec![None; n_last];
    let mut num_blind = 0usize;
    for c in 0..n_last {
        let is_blind = if k_prev <= 10 {
            // Each `f_last[c]` lies strictly inside a single chunk `m` and single quarter `q`.
            let per_q = 1usize << (10 - k_prev);
            let q_global = c / per_q;
            let m = q_global / 4;
            let q = q_global % 4;
            let (d0, d1) = ZkPolyLayout::data_quarters(m);
            q != d0 && q != d1
        } else if k_prev == 11 {
            // Each `f_last[c]` merges a half-chunk (quarters `2*h` and `2*h + 1`) of chunk `m`.
            // It contains a full 1024-element pure-random quarter unless BOTH quarters are data.
            let m = c / 2;
            let h = c % 2;
            let (d0, d1) = ZkPolyLayout::data_quarters(m);
            !(d0 == 2 * h && d1 == 2 * h + 1)
        } else {
            // `k_prev >= 12`: each `f_last[c]` merges >= 1 complete 4096-element chunk (>= 2048 randoms).
            true
        };
        if is_blind {
            blind_col[c] = Some(num_blind);
            num_blind += 1;
        }
    }

    let total_rows = n_final + q_last * (k_coset - 1) + 2 * k_last + cfg.ood_samples;
    assert!(
        num_blind >= total_rows,
        "ZK joint-rank insufficient blinds for '{}': {} blind cols < {} revealed rows (K_prev={})",
        cfg.name, num_blind, total_rows, k_prev
    );

    // Deterministic verifier challenges representative of a real WHIR round
    let mut tr = Transcript::new(b"bip32-pq-opt:zk-joint-rank-audit:v1");
    tr.absorb_bytes(0x01, cfg.name.as_bytes());
    let alphas_last: Vec<Fp4> = (0..k_last).map(|_| tr.challenge_fp4()).collect();
    let eq_alpha = build_eq_table(&alphas_last);
    let mut w_vec: Vec<Fp4> = (0..n_last).map(|_| tr.challenge_fp4()).collect();

    // When `num_blind <= 600` (all fast 3-round schedules with `K_prev = 10`, `num_blind = 512`),
    // run Gaussian elimination directly on the full `total_rows × num_blind` matrix `M_blind`.
    // When `num_blind > 600` (e.g. slow-CPU 2-round schedules with `K_prev <= 9`), build the
    // square right-projection `A = M_blind * P ∈ F_{p^4}^{R × R}` where each blind column `b`
    // fans into 6 distinct columns of `A` with random `Fp4` weights. Because
    // `rank(M_blind * P) <= rank(M_blind) <= R`, proving `rank(A) == R` is 100% SOUND (zero false positives)!
    let use_proj = num_blind > 600;
    let mat_cols = if use_proj { total_rows } else { num_blind };
    let proj_map: Vec<[(usize, Fp4); 6]> = if use_proj {
        (0..num_blind)
            .map(|b| {
                let mut entries = [(0usize, Fp4::ZERO); 6];
                for k in 0..6 {
                    let target = if k == 0 {
                        b % mat_cols
                    } else {
                        ((b.wrapping_mul(1_000_003) ^ (k * 2_654_435_761)) + k * 7919) % mat_cols
                    };
                    entries[k] = (target, tr.challenge_fp4());
                }
                entries
            })
            .collect()
    } else {
        Vec::new()
    };

    let add_entry = |row: &mut [Fp4], col: usize, val: Fp4| {
        if use_proj {
            for &(tc, w) in &proj_map[col] {
                row[tc] += val * w;
            }
        } else {
            row[col] += val;
        }
    };

    let mut rows: Vec<Vec<Fp4>> = Vec::with_capacity(total_rows);

    // 1. `FinalPoly[0..n_final]` rows: `FinalPoly[j] = sum_{u=0}^{K-1} eq(alphas, u) * f_last[K*j + u]`
    for j in 0..n_final {
        let mut row = vec![Fp4::ZERO; mat_cols];
        for u in 0..k_coset {
            if let Some(col) = blind_col[k_coset * j + u] {
                add_entry(&mut row, col, eq_alpha[u]);
            }
        }
        rows.push(row);
    }

    // 2. `q_last * (K - 1)` independent coset opening rows beyond `FinalPoly`
    let w_dom = Fp::two_adic_root(20);
    for qi in 0..q_last {
        let y = w_dom.pow(((qi + 1) * 7919) as u64);
        let mut y_pows = Vec::with_capacity(n_final);
        let mut cur = Fp::ONE;
        for _ in 0..n_final {
            y_pows.push(cur);
            cur *= y;
        }
        for u in 0..(k_coset - 1) {
            let mut row = vec![Fp4::ZERO; mat_cols];
            for j in 0..n_final {
                if let Some(col) = blind_col[k_coset * j + u] {
                    add_entry(&mut row, col, Fp4::from_fp(y_pows[j]));
                }
            }
            rows.push(row);
        }
    }

    // 3. `2 * k_last` WHIR internal folding sumcheck rows `(g_t(0), g_t(2))` for `t = 0..k_last`!
    // Track exact linear map from original `f_last[0..n_last]` to current folded coefficients.
    let mut cur_basis: Vec<Vec<(usize, Fp4)>> = (0..n_last)
        .map(|c| match blind_col[c] {
            Some(col) => vec![(col, Fp4::ONE)],
            None => Vec::new(),
        })
        .collect();
    for t in 0..k_last {
        let half = cur_basis.len() / 2;
        let mut row_g0 = vec![Fp4::ZERO; mat_cols];
        let mut row_g2 = vec![Fp4::ZERO; mat_cols];
        let two = Fp4::from_fp(Fp::TWO);
        for i in 0..half {
            let w0 = w_vec[2 * i];
            let w1 = w_vec[2 * i + 1];
            let w2 = two * w1 - w0;
            // g_t(0) = sum_i w0 * f_even[i]
            for &(col, coef) in &cur_basis[2 * i] {
                add_entry(&mut row_g0, col, w0 * coef);
                add_entry(&mut row_g2, col, -(w2 * coef)); // f(2) = 2*f1 - f0
            }
            for &(col, coef) in &cur_basis[2 * i + 1] {
                add_entry(&mut row_g2, col, two * w2 * coef);
            }
        }
        rows.push(row_g0);
        rows.push(row_g2);

        // Fold basis & weight vector with `alphas_last[t]`
        let a = alphas_last[t];
        let oma = Fp4::ONE - a;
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

    // 4. `ood_samples` out-of-domain evaluation rows `f_last(z_ood)` (`z_ood ∈ F_{p^4} \ F_p`)
    for _ in 0..cfg.ood_samples {
        let z_ood = tr.challenge_fp4();
        let mut row = vec![Fp4::ZERO; mat_cols];
        let mut zp = Fp4::ONE;
        for c in 0..n_last {
            if let Some(col) = blind_col[c] {
                add_entry(&mut row, col, zp);
            }
            zp *= z_ood;
        }
        rows.push(row);
    }

    assert_eq!(rows.len(), total_rows);

    // Exact Gaussian elimination over `F_{p^4}` (parallelized when `total_rows > 256`)!
    let mut rank = 0usize;
    let nt = num_threads();
    for col in 0..mat_cols {
        if rank == total_rows {
            break;
        }
        let Some(piv_rel) = rows[rank..].iter().position(|r| r[col] != Fp4::ZERO) else {
            continue;
        };
        let piv = rank + piv_rel;
        rows.swap(rank, piv);
        let inv_p = rows[rank][col].inv();
        for c in col..mat_cols {
            rows[rank][c] *= inv_p;
        }
        let (top, bot) = rows.split_at_mut(rank + 1);
        let piv_row = &top[rank];
        if bot.len() >= 128 && mat_cols - col >= 256 {
            let chunk = (bot.len() + nt - 1) / nt;
            thread::scope(|s| {
                for ch in bot.chunks_mut(chunk) {
                    s.spawn(move || {
                        for r in ch.iter_mut() {
                            let f = r[col];
                            if f != Fp4::ZERO {
                                for c in col..mat_cols {
                                    r[c] -= f * piv_row[c];
                                }
                            }
                        }
                    });
                }
            });
        } else {
            for r in bot.iter_mut() {
                let f = r[col];
                if f != Fp4::ZERO {
                    for c in col..mat_cols {
                        r[c] -= f * piv_row[c];
                    }
                }
            }
        }
        rank += 1;
    }

    assert_eq!(
        rank, total_rows,
        "ZK joint-rank audit FAILED for '{}': rank {} < {} rows (out of {} blind cols, K_prev={})!",
        cfg.name, rank, total_rows, num_blind, k_prev
    );
    (rank, num_blind)
}
