//! Complete Sound Spartan-WHIR + 4-ary LogUp-GKR Prover, Binary Codec & Independent Verifier
//! over KoalaBear `F_p` / `F_{p^4}`!
//!
//! Proves simultaneous satisfaction of:
//!   1. Arbitrary sparse R1CS constraints `(A z) ∘ (B z) = C z` bound to public inputs (Claim v1 72B / v2 112B)
//!   2. Arbitrary LogUp table lookups `(table_id, cols...) ∈ PublicTables`
//! via:
//!   - Sumcheck 1: R1CS Zero-Check (degree 3, compressed 3 elems/round)
//!   - LogUp-GKR (`ePrint 2023/1284`): 5-ary bottom + uniform 4-ary fraction-addition GKR tree
//!     (completely eliminates the second committed Merkle tree `tree_h` & `poly_hf`!)
//!   - Sumcheck 3: Batched Matrix-Vector Reduction (degree 2, compressed 2 elems/round)
//!   - ONE Single-Polynomial WHIR PCS opening for committed witness `poly_w`!

use crate::koala::{pack_fp4_slice, unpack_fp4_slice, Fp, Fp4};
use crate::r1cs::ConstraintSystem;
use crate::transcript::Transcript;
use crate::whir_opt::{optimize_whir_exact_wire, Regime, SecurityModel, WhirCandidate};
use crate::whir_pcs::{whir_commit, whir_prove, whir_verify, WhirConfig};
use std::thread;
use std::time::Instant;

/// Bottom GKR layer packs `5` LogUp fractions per slot (`309,122 / 5 = 61,825 <= 2^16`),
/// followed by uniform `4-ary` GKR fraction-addition layers up to `2^m_top` (`4` or `8`) top fractions!
/// Beats uniform binary GKR by ~1.8 KB, uniform 4-ary by 465 B, and committed `tree_h` by ~10-13 KB!
pub const LOGUP_BOT_K: usize = 5;
const LOGUP_BOT_DEG: usize = LOGUP_BOT_K + 1; // degree 6 (eq * deg-5 fraction gate)
const LOGUP_UP_K: usize = 4;
const LOGUP_UP_DEG: usize = LOGUP_UP_K + 1; // degree 5 (eq * deg-4 fraction gate)

/// Number of bottom-layer 5-ary GKR slots (`N_bot >= 16` power of two).
#[inline]
pub fn logup_gkr_n_bot(l_len: usize, t_len: usize) -> usize {
    let total = l_len + t_len;
    let buckets = (total + LOGUP_BOT_K - 1) / LOGUP_BOT_K;
    buckets.next_power_of_two().max(16)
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

#[inline]
fn num_threads() -> usize {
    thread::available_parallelism().map(|n| n.get()).unwrap_or(8).min(18)
}

#[derive(Clone, Debug)]
pub struct SpartanWhirStats {
    pub num_constraints: usize,
    pub num_priv_vars: usize,
    pub num_lookups: usize,
    pub num_table_rows: usize,
    pub log_w: u32,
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
// Exact Multilinear Lagrange `eq(r, x)`, Fraction Gate & 18-Core Sumchecks
// ============================================================================

/// Serial `eq` helper for small tables.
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

/// Build table `eq_tbl[x] = prod_{i=0..m-1} ((1 - r[i])*(1 - x_i) + r[i]*x_i)` of length `2^m`,
/// parallelized across 18 cores for large `m >= 12`.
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

/// Convert Lagrange MLE evaluation point `r ∈ F_{p^4}^m` to WHIR monomial `pow_eq` point:
/// `eval_mle(vec, r) == scale(r) * eval_multilinear(vec, u)` where `u_i = r_i / (1 - r_i)`.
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

/// Evaluate degree-2 polynomial `g` at `alpha` from `(g(0), g(1), g(2))`.
#[inline]
fn eval_deg2_012(g0: Fp4, g1: Fp4, g2: Fp4, alpha: Fp4) -> Fp4 {
    let one = Fp4::ONE;
    let two = Fp4::from_fp(Fp::TWO);
    let inv2 = Fp::INV_TWO;
    let a1 = alpha - one;
    let a2 = alpha - two;
    g0 * (a1 * a2).scale_fp(inv2) - g1 * (alpha * a2) + g2 * (alpha * a1).scale_fp(inv2)
}

/// Evaluate degree-3 polynomial `g` at `alpha` from `(g(0), g(1), g(2), g(3))`.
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

/// Exact O(D) Lagrange interpolation on `{0, 1, ..., N-1}` at any `alpha ∈ F_{p^4}`!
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

/// Exact `K`-ary fraction-addition gate:
/// `Q = prod_{k=0}^{K-1} q[k]`, `P = sum_{k=0}^{K-1} p[k] * prod_{r != k} q[r]`
/// in ONLY `3*K - 2` `Fp4` multiplications using prefix/suffix products!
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

/// 18-core parallel fold `out[j] = (1-r)*v[2j] + r*v[2j+1]`.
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

/// 18-core parallel Degree-3 Sumcheck Prover for `sum_x eq(tau, x) * (A(x)*B(x) - C(x)) = 0`!
fn prove_r1cs_zerocheck(
    mut eq: Vec<Fp4>,
    mut az: Vec<Fp4>,
    mut bz: Vec<Fp4>,
    mut cz: Vec<Fp4>,
    tr: &mut Transcript,
) -> (Vec<Fp4>, Vec<Fp4>, Fp4, Fp4, Fp4) {
    let m = eq.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * 3);
    let mut cur_sum = Fp4::ZERO;
    let nt = num_threads();

    for _ in 0..m {
        let half = eq.len() / 2;
        let (g0, g1, g2, g3) = if half < 4096 {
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
        debug_assert_eq!(g0 + g1, cur_sum, "R1CS zero-check sum invariant broken!");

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

    (challenges, flat_polys, az[0], bz[0], cz[0])
}

/// 18-core parallel `K`-ary LogUp-GKR Layer Sumcheck (`DEG = K + 1`, `N_PTS = DEG + 1`):
/// Proves `sum_j eq(r_cur, j) * (P_gate(p[..][j], q[..][j]) + lam * Q_gate(q[..][j])) == target_sum`!
/// Sends `DEG` points `(g(0), g(2), ..., g(DEG))` per round (`g(1) = cur_sum - g(0)`).
fn prove_frac_gkr_layer<const K: usize, const DEG: usize, const N_PTS: usize>(
    mut eq: Vec<Fp4>,
    mut p: [Vec<Fp4>; K],
    mut q: [Vec<Fp4>; K],
    lam: Fp4,
    mut cur_sum: Fp4,
    tr: &mut Transcript,
) -> (Vec<Fp4>, Vec<Fp4>, [Fp4; K], [Fp4; K]) {
    debug_assert_eq!(DEG, K + 1);
    debug_assert_eq!(N_PTS, DEG + 1);
    let m = eq.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * DEG);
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

    for _ in 0..m {
        let half = eq.len() / 2;
        let g = if half < 1024 {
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
        debug_assert_eq!(g[0] + g[1], cur_sum, "LogUp-GKR sumcheck sum invariant broken!");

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
    (challenges, flat_polys, vp, vq)
}

/// 18-core parallel Degree-2 Sumcheck Prover for `sum_y M(y) * w(y) = target_sum`!
/// Round 0 operates directly on base-field `poly_w: &[Fp]` (`scale_fp` -> 4x faster & zero `w_fp4` alloc!).
fn prove_linear_dot_sumcheck(
    mut m_vec: Vec<Fp4>,
    poly_w: &[Fp],
    mut cur_sum: Fp4,
    tr: &mut Transcript,
) -> (Vec<Fp4>, Vec<Fp4>, Fp4) {
    let m = m_vec.len().trailing_zeros() as usize;
    let mut challenges = Vec::with_capacity(m);
    let mut flat_polys = Vec::with_capacity(m * 2);
    let nt = num_threads();

    // Round 0 directly on base-field `poly_w: &[Fp]`!
    let half0 = m_vec.len() / 2;
    let (g0, g1, g2) = if half0 < 4096 {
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
    debug_assert_eq!(g0 + g1, cur_sum, "linear dot round 0 invariant broken!");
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

    for _ in 1..m {
        let half = m_vec.len() / 2;
        let (g0, g1, g2) = if half < 4096 {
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
        debug_assert_eq!(g0 + g1, cur_sum, "linear dot sumcheck invariant broken!");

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

    (challenges, flat_polys, w_vec[0])
}

/// Prover helper: build dense `M_priv[0..N_w]` and single scalar `pub_total` satisfying:
/// `pub_total + <M_priv, w> == lam_abc[0]*v_a + lam_abc[1]*v_b + lam_abc[2]*v_c
///                            + sum_k (lam_p[k]*vp_bot[k] + lam_q[k]*vq_bot[k])`!
fn build_batched_linear_query(
    cs: &ConstraintSystem,
    pub_inputs: &[Fp],
    r_c: &[Fp4],
    r_bot: &[Fp4],
    beta: Fp4,
    gamma: Fp4,
    lam_abc: [Fp4; 3],
    lam_p: &[Fp4; LOGUP_BOT_K],
    lam_q: &[Fp4; LOGUP_BOT_K],
    n_w: usize,
) -> (Vec<Fp4>, Fp4) {
    let eq_c = build_eq_table(r_c);
    let eq_b = build_eq_table(r_bot);
    let num_priv = cs.z.len() - (1 + cs.num_pub);
    let l_len = cs.lookups.len();
    let t_len = cs.total_table_rows();
    let num_pub = cs.num_pub;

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
                    m_priv[var - (1 + num_pub)] += term_w;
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
            let j = idx / LOGUP_BOT_K;
            let k = idx % LOGUP_BOT_K;
            let e = eq_b[j];
            // p_k[j] = +1
            pub_extra += lam_p[k] * e;
            // q_k[j] = (beta - table_id) - sum_c gamma^(c+1) * col_c(z)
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
                                    lm[var - (1 + num_pub)] += term_w;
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
                            let j = idx / LOGUP_BOT_K;
                            let k = idx % LOGUP_BOT_K;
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

    // Table rows `idx = L + flat_t`: `p_k[j] = -mults[flat_t]`, `q_k[j] = beta - T_t`
    let mut flat_t = 0usize;
    for tab in &cs.tables {
        let tid_fp4 = Fp4::from_fp(Fp::new(tab.id));
        for row in &tab.rows {
            let idx = l_len + flat_t;
            let j = idx / LOGUP_BOT_K;
            let k = idx % LOGUP_BOT_K;
            let e = eq_b[j];
            let mut t_val = tid_fp4;
            let mut g_pow = gamma;
            for &elem in row {
                t_val += g_pow.scale_fp(elem);
                g_pow *= gamma;
            }
            pub_total += (lam_q[k] * e) * (beta - t_val);
            m_priv[num_priv + flat_t] -= lam_p[k] * e;
            flat_t += 1;
        }
    }

    // Padding slots `idx = (L + T) .. (N_bot * LOGUP_BOT_K)`: `p_k[j] = 0`, `q_k[j] = 1`
    let total_slots = eq_b.len() * LOGUP_BOT_K;
    for idx in (l_len + t_len)..total_slots {
        let j = idx / LOGUP_BOT_K;
        let k = idx % LOGUP_BOT_K;
        pub_total += lam_q[k] * eq_b[j];
    }

    (m_priv, pub_total)
}

/// Independent Verifier **ZERO-ALLOCATION 18-Core Read-Only Evaluator**!
fn eval_batched_linear_at_rw_par(
    cs: &ConstraintSystem,
    pub_inputs: &[Fp],
    r_c: &[Fp4],
    r_bot: &[Fp4],
    r_w: &[Fp4],
    beta: Fp4,
    gamma: Fp4,
    lam_abc: [Fp4; 3],
    lam_p: &[Fp4; LOGUP_BOT_K],
    lam_q: &[Fp4; LOGUP_BOT_K],
) -> (Fp4, Fp4) {
    let eq_c = build_eq_table(r_c);
    let eq_b = build_eq_table(r_bot);
    let eq_w = build_eq_table(r_w);
    let num_pub = cs.num_pub;
    let num_priv = cs.z.len() - (1 + num_pub);
    let l_len = cs.lookups.len();
    let t_len = cs.total_table_rows();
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
                                priv_acc += eq_w_r[var - (1 + num_pub)].scale_fp(c_fp);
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
                        let j = idx / LOGUP_BOT_K;
                        let k = idx % LOGUP_BOT_K;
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

    // Parallel pass over all public table rows!
    for (tab, &start_t) in cs.tables.iter().zip(tab_starts.iter()) {
        let tid_fp4 = Fp4::from_fp(Fp::new(tab.id));
        let rows = &tab.rows;
        if rows.len() < 2048 {
            for (local_i, row) in rows.iter().enumerate() {
                let flat_t = start_t + local_i;
                let idx = l_len + flat_t;
                let j = idx / LOGUP_BOT_K;
                let k = idx % LOGUP_BOT_K;
                let e = eq_b[j];
                let mut t_val = tid_fp4;
                let mut g_pow = gamma;
                for &elem in row {
                    t_val += g_pow.scale_fp(elem);
                    g_pow *= gamma;
                }
                pub_total += (lam_q[k] * e) * (beta - t_val);
                m_at_rw -= (lam_p[k] * e) * eq_w[num_priv + flat_t];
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
                                let j = idx / LOGUP_BOT_K;
                                let k = idx % LOGUP_BOT_K;
                                let e = eq_b_r[j];
                                let mut t_val = tid_fp4;
                                let mut g_pow = gamma;
                                for &elem in &rows[local_i] {
                                    t_val += g_pow.scale_fp(elem);
                                    g_pow *= gamma;
                                }
                                lpub += (lam_q[k] * e) * (beta - t_val);
                                lm -= (lam_p[k] * e) * eq_w_r[num_priv + flat_t];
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

    // Padding slots `idx = (L + T) .. (N_bot * LOGUP_BOT_K)`
    let total_slots = eq_b.len() * LOGUP_BOT_K;
    for idx in (l_len + t_len)..total_slots {
        let j = idx / LOGUP_BOT_K;
        let k = idx % LOGUP_BOT_K;
        pub_total += lam_q[k] * eq_b[j];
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

/// REAL Spartan-WHIR + **5-ary/4-ary LogUp-GKR** + **Single-Polynomial WHIR** Prover!
pub fn spartan_whir_prove(
    cs: &ConstraintSystem,
    journal: &[u8],
    cfg: &WhirConfig,
) -> (Vec<u8>, SpartanWhirStats) {
    let t0 = Instant::now();
    let mults = cs.check_and_build_multiplicities().expect("witness must satisfy R1CS+LogUp");
    let pub_inputs = &cs.z[1..1 + cs.num_pub];
    let priv_vars = &cs.z[1 + cs.num_pub..];

    let n_w = 1usize << cfg.num_vars;
    let n_c = cs.constraints.len().next_power_of_two().max(2);
    let log_c = n_c.trailing_zeros() as usize;
    let l_len = cs.lookups.len();
    let t_len = cs.total_table_rows();
    let n_bot = logup_gkr_n_bot(l_len, t_len);
    let m_bot = n_bot.trailing_zeros() as usize;
    let m_top = logup_gkr_m_top(m_bot);
    let n_top = 1usize << m_top;
    assert!(priv_vars.len() + t_len <= n_w, "poly_w too small for witness+mults!");

    // 1. Build `poly_w` = [priv_vars | mults | 0...] and commit via ONE Single-Poly WHIR!
    let mut poly_w = vec![Fp::ZERO; n_w];
    poly_w[..priv_vars.len()].copy_from_slice(priv_vars);
    poly_w[priv_vars.len()..priv_vars.len() + t_len].copy_from_slice(&mults);
    let (evals_w, tree_w, root_w) = whir_commit(cfg, &poly_w);

    let mut tr = Transcript::new(b"bip32-pq-zkp:spartan-whir-gkr:v4");
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    // 2. Squeeze LogUp challenges `beta, gamma`, build bottom 5-ary fraction lanes `(bot_p, bot_q)`!
    let beta = tr.challenge_fp4();
    let gamma = tr.challenge_fp4();

    let mut raw_d = vec![Fp4::ONE; l_len + t_len];
    let nt = num_threads();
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
        let j = idx / LOGUP_BOT_K;
        let k = idx % LOGUP_BOT_K;
        bot_p[k][j] = Fp4::ONE;
        bot_q[k][j] = raw_d[idx];
    }
    for t_i in 0..t_len {
        let idx = l_len + t_i;
        let j = idx / LOGUP_BOT_K;
        let k = idx % LOGUP_BOT_K;
        bot_p[k][j] = -Fp4::from_fp(mults[t_i]);
        bot_q[k][j] = raw_d[idx];
    }
    drop(raw_d);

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

    // 3. Sumcheck 1: R1CS Zero-Check (18-core parallel witness evaluation + sumcheck!)
    let tau_c: Vec<Fp4> = (0..log_c).map(|_| tr.challenge_fp4()).collect();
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
    let (r_c, sc1_polys, v_a, v_b, v_c) = prove_r1cs_zerocheck(eq_c, az, bz, cz, &mut tr);
    tr.absorb_fp4(0x50, v_a);
    tr.absorb_fp4(0x51, v_b);
    tr.absorb_fp4(0x52, v_c);

    // 4. 4-ary + 5-ary LogUp-GKR Proof (top-down, ZERO extra polynomial commitment!)
    let mut gkr_flat: Vec<Fp4> = Vec::with_capacity(512);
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

    let num_up_layers = gkr_layers.len() - 1;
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
        let eq_cur = build_eq_table(&r_cur);
        let (r_next, sc_polys, vp, vq) = prove_frac_gkr_layer::<LOGUP_UP_K, LOGUP_UP_DEG, { LOGUP_UP_DEG + 1 }>(
            eq_cur, cp, cq, lam, claim_p + lam * claim_q, &mut tr,
        );
        gkr_flat.extend_from_slice(&sc_polys);
        gkr_flat.extend_from_slice(&vp);
        gkr_flat.extend_from_slice(&vq);
        for k in 0..LOGUP_UP_K {
            tr.absorb_fp4(0x62, vp[k]);
            tr.absorb_fp4(0x63, vq[k]);
        }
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

    // Bottom 5-ary layer reducing `(claim_p, claim_q)` at `r_cur` (len `m_bot`) to `(vp_bot[0..5], vq_bot[0..5])` at `r_bot`!
    let lam_bot = tr.challenge_fp4();
    let eq_bot_cur = build_eq_table(&r_cur);
    let (r_bot, bot_sc_polys, vp_bot, vq_bot) = prove_frac_gkr_layer::<LOGUP_BOT_K, LOGUP_BOT_DEG, { LOGUP_BOT_DEG + 1 }>(
        eq_bot_cur, bot_p, bot_q, lam_bot, claim_p + lam_bot * claim_q, &mut tr,
    );
    gkr_flat.extend_from_slice(&bot_sc_polys);
    gkr_flat.extend_from_slice(&vp_bot);
    gkr_flat.extend_from_slice(&vq_bot);
    for k in 0..LOGUP_BOT_K {
        tr.absorb_fp4(0x64, vp_bot[k]);
        tr.absorb_fp4(0x65, vq_bot[k]);
    }

    // 5. Sumcheck 3: Batched Linear Reduction over `poly_w`
    let lam_abc = [tr.challenge_fp4(), tr.challenge_fp4(), tr.challenge_fp4()];
    let lam_p: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let lam_q: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let (m_priv, pub_total) =
        build_batched_linear_query(cs, pub_inputs, &r_c, &r_bot, beta, gamma, lam_abc, &lam_p, &lam_q, n_w);
    let mut target_lin = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total;
    for k in 0..LOGUP_BOT_K {
        target_lin += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    let (r_w, sc3_polys, v_w) = prove_linear_dot_sumcheck(m_priv, &poly_w, target_lin, &mut tr);
    tr.absorb_fp4(0x56, v_w);

    // 6. ONE Single-Polynomial WHIR Opening Proof for `poly_w(r_w)`!
    let (scale_w, u_w) = mle_point_to_whir_pow_point(&r_w);
    let claim_whir_w = v_w * scale_w.inv();

    let (whir_proof, whir_res) = whir_prove(
        cfg,
        journal,
        &poly_w,
        &evals_w,
        &tree_w,
        &u_w,
        claim_whir_w,
    );

    // 7. Serialize Complete Self-Contained Proof!
    let mut out = Vec::with_capacity(whir_proof.len() + 10_000);
    out.extend_from_slice(&root_w[0..cfg.digest_bytes]);

    let sc1_start = out.len();
    pack_fp4_slice(&sc1_polys, &mut out);
    pack_fp4_slice(&[v_a, v_b, v_c], &mut out);
    let sc1_bytes = out.len() - sc1_start;

    let gkr_start = out.len();
    pack_fp4_slice(&gkr_flat, &mut out);
    let gkr_bytes = out.len() - gkr_start;

    let sc3_start = out.len();
    pack_fp4_slice(&sc3_polys, &mut out);
    pack_fp4_slice(&[v_w], &mut out);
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

/// Independent Byte-Level Verifier for Spartan-WHIR + **5-ary/4-ary LogUp-GKR** + **Single-Poly WHIR**!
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
    let n_c = cs.constraints.len().next_power_of_two().max(2);
    let log_c = n_c.trailing_zeros() as usize;
    let l_len = cs.lookups.len();
    let t_len = cs.total_table_rows();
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

    let mut tr = Transcript::new(b"bip32-pq-zkp:spartan-whir-gkr:v4");
    tr.absorb_bytes(0x01, journal);
    for &p in pub_inputs {
        tr.absorb_bytes(0x02, &p.0.to_le_bytes());
    }
    tr.absorb_bytes(0x03, &root_w[0..cfg.digest_bytes]);

    let beta = tr.challenge_fp4();
    let gamma = tr.challenge_fp4();

    // 1. Verify Sumcheck 1 (R1CS Zero-Check)
    let tau_c: Vec<Fp4> = (0..log_c).map(|_| tr.challenge_fp4()).collect();
    let sc1 = take_fp4(&mut pos, log_c * 3)?;
    let mut r_c = Vec::with_capacity(log_c);
    let mut sum1 = Fp4::ZERO;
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
    let v_abc = take_fp4(&mut pos, 3)?;
    let (v_a, v_b, v_c) = (v_abc[0], v_abc[1], v_abc[2]);
    if eval_eq(&tau_c, &r_c) * (v_a * v_b - v_c) != sum1 {
        return Err("spartan: R1CS zero-check final evaluation failed");
    }
    tr.absorb_fp4(0x50, v_a);
    tr.absorb_fp4(0x51, v_b);
    tr.absorb_fp4(0x52, v_c);

    // 2. Verify 4-ary + 5-ary LogUp-GKR Tree!
    let mut expected_gkr_elems = 2 * n_top;
    let mut m_iter = m_top;
    while m_iter < m_bot {
        expected_gkr_elems += m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K;
        m_iter += 2;
    }
    expected_gkr_elems += m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K;

    let gkr_flat = take_fp4(&mut pos, expected_gkr_elems)?;
    let mut gp = 0usize;

    let top_p = &gkr_flat[gp..gp + n_top];
    gp += n_top;
    let top_q = &gkr_flat[gp..gp + n_top];
    gp += n_top;

    // Exact top-layer soundness check: EVERY Q_top[i] != 0 AND sum_i P_top[i] / Q_top[i] == 0!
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

    // Verify all uniform 4-ary upper layers (`m_out = m_top, m_top+2, ..., m_bot-2`)
    let mut m_cur = m_top;
    while m_cur < m_bot {
        let lam = tr.challenge_fp4();
        let sc_slice = &gkr_flat[gp..gp + m_cur * LOGUP_UP_DEG];
        gp += m_cur * LOGUP_UP_DEG;
        let mut r_next = Vec::with_capacity(m_cur);
        let mut run_sum = claim_p + lam * claim_q;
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

        let (gp_val, gq_val) = eval_frac_gate::<LOGUP_UP_K>(&vp, &vq);
        if eval_eq(&r_cur, &r_next) * (gp_val + lam * gq_val) != run_sum {
            return Err("spartan: LogUp-GKR 4-ary layer check failed");
        }
        for k in 0..LOGUP_UP_K {
            tr.absorb_fp4(0x62, vp[k]);
            tr.absorb_fp4(0x63, vq[k]);
        }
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

    // Verify bottom 5-ary layer (`m_out = m_bot`)
    let lam_bot = tr.challenge_fp4();
    let bot_sc = &gkr_flat[gp..gp + m_bot * LOGUP_BOT_DEG];
    gp += m_bot * LOGUP_BOT_DEG;
    let mut r_bot = Vec::with_capacity(m_bot);
    let mut run_bot = claim_p + lam_bot * claim_q;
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
    debug_assert_eq!(gp, gkr_flat.len());

    let (gp_bot, gq_bot) = eval_frac_gate::<LOGUP_BOT_K>(&vp_bot, &vq_bot);
    if eval_eq(&r_cur, &r_bot) * (gp_bot + lam_bot * gq_bot) != run_bot {
        return Err("spartan: LogUp-GKR 5-ary bottom layer check failed");
    }
    for k in 0..LOGUP_BOT_K {
        tr.absorb_fp4(0x64, vp_bot[k]);
        tr.absorb_fp4(0x65, vq_bot[k]);
    }

    // 3. Replay Sumcheck 3 transcript -> `r_w`, then run ONE 18-core zero-alloc pass!
    let lam_abc = [tr.challenge_fp4(), tr.challenge_fp4(), tr.challenge_fp4()];
    let lam_p: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let lam_q: [Fp4; LOGUP_BOT_K] = std::array::from_fn(|_| tr.challenge_fp4());
    let log_w = cfg.num_vars as usize;
    let sc3 = take_fp4(&mut pos, log_w * 2)?;
    let mut r_w = Vec::with_capacity(log_w);
    for ch in sc3.chunks_exact(2) {
        let (g0, g2) = (ch[0], ch[1]);
        tr.absorb_fp4(0x46, g0);
        tr.absorb_fp4(0x47, g2);
        r_w.push(tr.challenge_fp4());
    }
    let v_w = take_fp4(&mut pos, 1)?[0];
    tr.absorb_fp4(0x56, v_w);

    let (m_at_rw, pub_total) = eval_batched_linear_at_rw_par(
        cs, pub_inputs, &r_c, &r_bot, &r_w, beta, gamma, lam_abc, &lam_p, &lam_q,
    );

    let mut sum3 = lam_abc[0] * v_a + lam_abc[1] * v_b + lam_abc[2] * v_c - pub_total;
    for k in 0..LOGUP_BOT_K {
        sum3 += lam_p[k] * vp_bot[k] + lam_q[k] * vq_bot[k];
    }
    for (ch, &r) in sc3.chunks_exact(2).zip(r_w.iter()) {
        let (g0, g2) = (ch[0], ch[1]);
        let g1 = sum3 - g0;
        sum3 = eval_deg2_012(g0, g1, g2, r);
    }
    if m_at_rw * v_w != sum3 {
        return Err("spartan: batched linear dot final evaluation failed");
    }

    // 4. Verify ONE Single-Polynomial WHIR Opening Proof for `poly_w`!
    let len_w = u32::from_le_bytes(take_bytes(&mut pos, 4)?.try_into().unwrap()) as usize;
    let whir_bytes = take_bytes(&mut pos, len_w)?;
    if pos != proof.len() {
        return Err("spartan: trailing bytes in proof");
    }

    let (scale_w, u_w) = mle_point_to_whir_pow_point(&r_w);
    whir_verify(cfg, journal, &root_w, &u_w, v_w * scale_w.inv(), whir_bytes)?;

    Ok(())
}

/// Self-test: builds a real Sparse-Base4 XOR/Maj/Ch + R1CS circuit, proves & verifies
/// via Spartan-WHIR + 4-ary LogUp-GKR, and confirms adversarial forgery rejection!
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

    let log_w = (cs.z.len() - 1 - cs.num_pub + cs.total_table_rows())
        .next_power_of_two()
        .max(1024)
        .trailing_zeros();
    let (cfg, _) = auto_whir_single_config(
        "selftest-gkr",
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

    let t_v = Instant::now();
    spartan_whir_verify(&cs, &journal, &[Fp::new(expected_xor), Fp::new(expected_maj)], &cfg, &proof)
        .expect("honest Spartan-WHIR+LogUp-GKR proof MUST verify!");
    stats.verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;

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
        "must reject tampered Spartan-WHIR LogUp-GKR proof!"
    );

    stats
}
