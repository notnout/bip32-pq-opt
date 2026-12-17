//! Real End-to-End WHIR Multilinear Polynomial Commitment Scheme (`ePrint 2024/1586`) with:
//! - KoalaBear `F_p` (`p = 2^31 - 2^24 + 1`) + generic zero-scalar-mul extensions `F_{p^5}`, `F_{p^6}`, `F_{p^7}`
//! - Mixed-Field `GKR(E_gkr) + WHIR(E_pcs)` via exact base-field inner-product decomposition +
//!   `O(m)` tensor-algebra verifier evaluation in `E_pcs[X]/(f_gkr(X))` (`Fp5+Fp6`, `Fp6+Fp7`, `Fp5+Fp5`)!
//! - Half-Step `H_23` & Arbitrary Non-Power-of-2 Multi-Coset Domains (`1 <= C <= 127` disjoint cosets!)
//! - 144-Bit State-Salted Single-Block `SKS-FS` / `μSKS-FS` + Nested Continuous Threshold PoW +
//!   Affine-Space Shift-Combiner MCA matching explicit `BCHKS25` Theorem 1.5!
//! - Parallel 18-core ARM64 NEON Montgomery DIF Bit-Reversed NTT + `FEAT_SHA256` Octopus Merged Merkle Trees!

use crate::koala::{
    bit_reverse, build_twiddles_mont, eval_bitrev_coset_ext_multi, eval_bitrev_coset_fp_multi,
    fold_bitrev_coset_ext_multi, ntt_dif_ext_shifted_into, ntt_dif_ext_shifted_serial,
    ntt_dif_fp_shifted_into, ntt_dif_fp_shifted_serial, pack_ext_slice, pack_fp_slice,
    unpack_ext_slice, unpack_fp_slice, ExtField, Fp, Fp5, KOALA_W,
};
use crate::octopus_merkle::{hash_leaf_hw, verify_octopus_general, OctopusMerkleTree};
use crate::rng::zeroize_ext;
use crate::transcript::Transcript;
use std::thread;
use std::time::Instant;

/// Strict-QROM Zero-Gap Explicit `BCHKS25` Theorem 1.5 + Mixed-Field + 144-bit State-Salted `SKS-FS` schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrictSksSchedule {
    /// GKR / Spartan extension degree (`5` for `Fp5`, `6` for `Fp6`).
    pub ext_gkr_deg: u32,
    /// WHIR PCS extension degree (`6` for `Fp6`, `7` for `Fp7`).
    pub ext_pcs_deg: u32,
    /// `μSKS-FS` chain length for deg-9 3-bit SHA Bit-GKR Sumcheck B challenges (`0` if unused).
    pub sc9_t: u64,
    /// `μSKS-FS` chain length for deg-5 4-ary/5-ary LogUp-GKR & Sumcheck A challenges.
    pub sc5_t: u64,
    /// `μSKS-FS` chain length for deg-3 R1CS SC1 zero-check challenges.
    pub sc3_t: u64,
    /// `μSKS-FS` chain length for deg-2 SC3 + GKR batching challenges over `F_{p^{ext_gkr}}`.
    pub sc2_gkr_t: u64,
    /// `μSKS-FS` chain length for deg-2 WHIR folding sumcheck challenges over `F_{p^{ext_pcs}}`.
    pub sc2_pcs_t: u64,
    /// `SKS-FS` chain length before squeezing LogUp `(beta, gamma)`.
    pub logup_t: u64,
    /// `μSKS-FS` chain length before squeezing Mixed-Field batching scalar `gamma_mix ∈ F_{p^{ext_pcs}}`.
    pub batch_t: u64,
    /// Subgroup base log2 per WHIR round (`<= 24`, e.g. `23` for half-step `H_23`, `21` for `H_21`).
    pub dom_base_log2s: Vec<u32>,
    /// Disjoint coset count per WHIR round (`1..=127`, certified disjoint across all folds!).
    pub coset_counts: Vec<usize>,
    /// `BCHKS25` Theorem 1.5 list-decoding multiplicity `m >= 3` per round.
    pub bchks_ms: Vec<u32>,
    /// Per-round, per-folding-step `BCHKS25` `SKS-FS` chain lengths (`fold_ts[r].len() == fold_ks[r]`).
    pub fold_ts: Vec<Vec<u64>>,
    /// Per-round affine shift-combiner MCA `SKS-FS` chain length (`0` for round 0, `>= 1` for `r >= 1`).
    pub shift_ts: Vec<u64>,
    /// Per-round query-phase total `SKS-FS` chain work `L = K * T`.
    pub query_t_effs: Vec<u64>,
    /// Per-round parallel `SKS-FS` branch count `K` (`1` for NIST64, `16` for unbounded depth MC).
    pub k_branches: Vec<u32>,
    /// Per-round continuous nested threshold PoW difficulty `P >= 1`.
    pub query_p_pows: Vec<u64>,
}

#[derive(Clone, Debug)]
pub struct WhirConfig {
    pub name: &'static str,
    pub num_vars: u32,
    pub digest_bytes: usize,
    pub ood_samples: usize,
    /// Folding schedule `[k_0, k_1, ..., k_{R-1}]` (total folded vars = sum(k), remaining = final poly vars).
    pub fold_ks: Vec<u32>,
    /// Log2 base inverse rate for each committed Merkle tree `[r_0, r_1, ..., r_{R-1}]` (len == fold_ks.len()).
    pub inv_rate_log2s: Vec<u32>,
    /// STIR shift queries into each committed Merkle tree `[q_0, q_1, ..., q_{R-1}]` (len == fold_ks.len()).
    pub queries: Vec<usize>,
    /// Legacy power-of-2 PoW grinding bits per query round `[pow_0, ..., pow_{R-1}]` (used when `sks == None`).
    pub pow_bits: Vec<u32>,
    /// Optional Strict-QROM Mixed-Field + 144-bit State-Salted `SKS-FS` + Half-Step `H_23` Multi-Coset schedule.
    pub sks: Option<StrictSksSchedule>,
}

impl WhirConfig {
    #[inline]
    pub fn ext_gkr_deg(&self) -> u32 {
        self.sks.as_ref().map(|s| s.ext_gkr_deg).unwrap_or(5)
    }

    #[inline]
    pub fn ext_pcs_deg(&self) -> u32 {
        self.sks.as_ref().map(|s| s.ext_pcs_deg).unwrap_or(5)
    }

    /// Exact `(dom_base_log2, coset_count)` for round `r` given remaining `cur_vars` at start of round `r`.
    #[inline]
    pub fn round_domain(&self, r: usize, cur_vars: u32) -> (u32, usize) {
        if let Some(ref s) = self.sks {
            (s.dom_base_log2s[r], s.coset_counts[r])
        } else {
            let dom_log2 = cur_vars + self.inv_rate_log2s[r];
            if dom_log2 <= 24 {
                (dom_log2, 1usize)
            } else {
                (24u32, 1usize << (dom_log2 - 24))
            }
        }
    }

    #[inline]
    pub fn round_num_leaves(&self, r: usize, cur_vars: u32) -> usize {
        let (dom_base, cosets) = self.round_domain(r, cur_vars);
        cosets << (dom_base - self.fold_ks[r])
    }
}

#[derive(Clone, Debug)]
pub struct WhirBenchResult {
    pub name: &'static str,
    pub proof_bytes: usize,
    pub merkle_bytes: usize,
    pub leaf_bytes: usize,
    pub sumcheck_ood_bytes: usize,
    pub final_poly_bytes: usize,
    pub commit_ms: f64,
    pub prove_ms: f64,
    pub verify_ms: f64,
    pub verifier_hashes: usize,
    pub unique_queries_per_round: Vec<usize>,
    pub siblings_per_round: Vec<usize>,
}

// ============================================================================
// Generic Multilinear & Univariate Evaluation Helpers
// ============================================================================

/// Build table `w[b] = prod_{i=0..m-1} z[i]^{b_i}` of length `2^m`.
pub(crate) fn build_pow_eq_table<E: ExtField>(z: &[E]) -> Vec<E> {
    let m = z.len();
    let mut w = Vec::with_capacity(1usize << m);
    w.push(E::ONE);
    for &zi in z {
        let cur_len = w.len();
        for idx in 0..cur_len {
            let v = w[idx] * zi;
            w.push(v);
        }
    }
    w
}

/// Add `scale * pow_eq_table(pow_vec(y, m))` into `w` in-place.
pub(crate) fn add_univariate_weight<E: ExtField>(w: &mut [E], y: E, scale: E) {
    let m = w.len().trailing_zeros() as usize;
    let mut pows = Vec::with_capacity(m);
    let mut cur = y;
    for _ in 0..m {
        pows.push(cur);
        cur = cur.sq();
    }
    let mut term = Vec::with_capacity(w.len());
    term.push(scale);
    for &p in &pows {
        let len = term.len();
        for i in 0..len {
            let v = term[i] * p;
            term.push(v);
        }
    }
    for (dst, src) in w.iter_mut().zip(term.iter()) {
        *dst += *src;
    }
}

/// Direct multilinear evaluation `f(z) = sum_b coeffs[b] * prod_i z[i]^{b_i}`.
pub fn eval_multilinear_fp<E: ExtField>(coeffs: &[Fp], z: &[E]) -> E {
    let w = build_pow_eq_table(z);
    let mut acc = E::ZERO;
    for (&c, &wi) in coeffs.iter().zip(w.iter()) {
        acc += wi.scale_fp(c);
    }
    acc
}

pub fn eval_multilinear_ext<E: ExtField>(coeffs: &[E], z: &[E]) -> E {
    let w = build_pow_eq_table(z);
    let mut acc = E::ZERO;
    for (&c, &wi) in coeffs.iter().zip(w.iter()) {
        acc += c * wi;
    }
    acc
}

/// Evaluate univariate polynomial `hat_f(y) = sum_b coeffs[b] * y^b` via Horner's rule.
fn eval_univariate_ext<E: ExtField>(coeffs: &[E], y: E) -> E {
    let mut acc = E::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc * y + c;
    }
    acc
}

/// Exact Lagrange evaluation of degree-2 polynomial `g` at `alpha` from `(g(0), g(1), g(2))`.
#[inline]
fn eval_deg2_from_012<E: ExtField>(g0: E, g1: E, g2: E, alpha: E) -> E {
    let one = E::ONE;
    let two = E::from_fp(Fp::TWO);
    let inv2 = Fp::INV_TWO;
    let a_m1 = alpha - one;
    let a_m2 = alpha - two;
    let l0 = (a_m1 * a_m2).scale_fp(inv2);
    let l1 = -(alpha * a_m2);
    let l2 = (alpha * a_m1).scale_fp(inv2);
    g0 * l0 + g1 * l1 + g2 * l2
}

/// Lift an element `x ∈ G` into `P` via base-field coordinate decomposition batched by `gmix_pows[d] = gamma_mix^d`.
#[inline]
pub(crate) fn lift_and_mix<G: ExtField, P: ExtField>(x: G, gmix_pows: &[P]) -> P {
    let c = x.coeffs();
    let mut acc = P::from_fp(c[0]);
    for d in 1..G::DEG {
        acc += gmix_pows[d].scale_fp(c[d]);
    }
    acc
}

/// Apply precomputed `Fp`-linear lift basis `u_basis[b] = lift(gamma * e_b) ∈ P` to any `x ∈ G`!
#[inline]
pub(crate) fn apply_lift_basis<G: ExtField, P: ExtField>(x: G, u_basis: &[P]) -> P {
    let c = x.coeffs();
    let mut acc = u_basis[0].scale_fp(c[0]);
    for d in 1..G::DEG {
        acc += u_basis[d].scale_fp(c[d]);
    }
    acc
}

/// Run `k` sumcheck rounds on `(coeffs, weight)`, folding LSB variable each round
/// (18-core parallel for large `half`), with optional per-step `BCHKS25` `SKS-FS` stretching!
fn run_sumcheck_rounds<E: ExtField>(
    coeffs: &mut Vec<E>,
    weight: &mut Vec<E>,
    cur_sum: &mut E,
    k: u32,
    fold_ts: Option<&[u64]>,
    sc2_min_t: u64,
    k_branches: u32,
    transcript: &mut Transcript,
    sc_polys: &mut Vec<(E, E)>,
) -> Vec<E> {
    let mut alphas = Vec::with_capacity(k as usize);
    let nt = thread::available_parallelism().map(|n| n.get()).unwrap_or(8).min(18);
    for step in 0..(k as usize) {
        let half = coeffs.len() / 2;
        let (g0, g1, g2) = if half < 4096 {
            let (mut g0, mut g1, mut g2) = (E::ZERO, E::ZERO, E::ZERO);
            for j in 0..half {
                let c0 = coeffs[2 * j]; let c1 = coeffs[2 * j + 1];
                let w0 = weight[2 * j]; let w1 = weight[2 * j + 1];
                g0 += c0 * w0;
                g1 += c1 * w1;
                g2 += ((c1 + c1) - c0) * ((w1 + w1) - w0);
            }
            (g0, g1, g2)
        } else {
            let chunk = (half + nt - 1) / nt;
            let (cr, wr) = (coeffs.as_slice(), weight.as_slice());
            thread::scope(|s| {
                let handles: Vec<_> = (0..nt)
                    .map(|t| {
                        let lo = t * chunk;
                        let hi = ((t + 1) * chunk).min(half);
                        s.spawn(move || {
                            let (mut g0, mut g1, mut g2) = (E::ZERO, E::ZERO, E::ZERO);
                            for j in lo..hi {
                                let c0 = cr[2 * j]; let c1 = cr[2 * j + 1];
                                let w0 = wr[2 * j]; let w1 = wr[2 * j + 1];
                                g0 += c0 * w0;
                                g1 += c1 * w1;
                                g2 += ((c1 + c1) - c0) * ((w1 + w1) - w0);
                            }
                            (g0, g1, g2)
                        })
                    })
                    .collect();
                let mut tot = (E::ZERO, E::ZERO, E::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1; tot.2 += x.2;
                }
                tot
            })
        };
        debug_assert_eq!(g0 + g1, *cur_sum, "sumcheck round invariant broken!");

        sc_polys.push((g0, g2));
        transcript.absorb_ext(0x10, g0);
        transcript.absorb_ext(0x11, g2);
        if let Some(fts) = fold_ts {
            let t_step = fts[step].max(sc2_min_t);
            transcript.sks_stretch(t_step, k_branches);
        }
        let alpha = transcript.challenge_ext::<E>();
        alphas.push(alpha);

        *cur_sum = eval_deg2_from_012(g0, g1, g2, alpha);

        let one_minus_a = E::ONE - alpha;
        if half < 8192 {
            let mut next_c = Vec::with_capacity(half);
            let mut next_w = Vec::with_capacity(half);
            for j in 0..half {
                next_c.push(one_minus_a * coeffs[2 * j] + alpha * coeffs[2 * j + 1]);
                next_w.push(one_minus_a * weight[2 * j] + alpha * weight[2 * j + 1]);
            }
            *coeffs = next_c;
            *weight = next_w;
        } else {
            let mut next_c = vec![E::ZERO; half];
            let mut next_w = vec![E::ZERO; half];
            let chunk = (half + nt - 1) / nt;
            let (cr, wr) = (coeffs.as_slice(), weight.as_slice());
            thread::scope(|s| {
                for (t, (nc, nw)) in next_c.chunks_mut(chunk).zip(next_w.chunks_mut(chunk)).enumerate() {
                    let start = t * chunk;
                    s.spawn(move || {
                        for off in 0..nc.len() {
                            let j = start + off;
                            nc[off] = one_minus_a * cr[2 * j] + alpha * cr[2 * j + 1];
                            nw[off] = one_minus_a * wr[2 * j] + alpha * wr[2 * j + 1];
                        }
                    });
                }
            });
            *coeffs = next_c;
            *weight = next_w;
        }
    }
    alphas
}

/// Streaming Sub-Coset Base-Field (`Fp`) WHIR Commitment supporting ANY `1 <= coset_count <= 127`
/// disjoint cosets `3^c * H_{dom_base_log2}` (`dom_base_log2 <= 24`, including half-step `H_23`!)!
fn commit_fp_multicoset_streaming(
    coeffs: &[Fp],
    dom_base_log2: u32,
    coset_count: usize,
    fold_k: u32,
    digest_bytes: usize,
) -> OctopusMerkleTree {
    assert!(dom_base_log2 <= 24 && (1..=127).contains(&coset_count));
    let coset_sz = 1usize << fold_k;
    let leaves_per_coset = 1usize << (dom_base_log2 - fold_k);
    let total_leaves = coset_count * leaves_per_coset;
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    let coeffs_log2 = coeffs.len().next_power_of_two().trailing_zeros();
    let chunk_log2 = dom_base_log2.min(18).max(coeffs_log2).max(fold_k);
    let split_bits = dom_base_log2 - chunk_log2;
    let num_chunks = 1usize << split_bits;
    let total_chunks = coset_count * num_chunks;
    let chunk_len = 1usize << chunk_log2;
    let leaves_per_chunk = chunk_len / coset_sz;
    let w_sub = Fp::two_adic_root(dom_base_log2);

    let tw_mont = build_twiddles_mont(chunk_log2);
    let mut leaf_hashes = vec![[0u8; 32]; total_leaves];

    if total_chunks >= 2 {
        let active_threads = n_threads.min(total_chunks);
        let chunks_per_thread = (total_chunks + active_threads - 1) / active_threads;
        let leaves_per_thread = chunks_per_thread * leaves_per_chunk;
        let tw_ref = &tw_mont;
        let alpha_cosets: Vec<Fp> = (0..coset_count)
            .map(|c| if c == 0 { Fp::ONE } else { Fp(KOALA_W).pow(c as u64) })
            .collect();
        let b_shifts: Vec<Fp> = (0..num_chunks)
            .map(|b| {
                let b_rev = if split_bits == 0 { 0 } else { bit_reverse(b, split_bits) };
                w_sub.pow(b_rev as u64)
            })
            .collect();
        let alpha_ref = &alpha_cosets;
        let b_ref = &b_shifts;
        thread::scope(|s| {
            for (t_idx, h_thread) in leaf_hashes
                .chunks_mut(leaves_per_thread)
                .enumerate()
            {
                let start_chunk = t_idx * chunks_per_thread;
                s.spawn(move || {
                    let mut buf = vec![Fp::ZERO; chunk_len];
                    let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
                    for (local_ch, h_chunk) in h_thread.chunks_exact_mut(leaves_per_chunk).enumerate() {
                        let global_ch = start_chunk + local_ch;
                        let c = global_ch / num_chunks;
                        let b = global_ch % num_chunks;
                        let shift = alpha_ref[c] * b_ref[b];
                        ntt_dif_fp_shifted_serial(coeffs, shift, &mut buf, tw_ref);
                        for (local_i, dst) in h_chunk.iter_mut().enumerate() {
                            packed.clear();
                            pack_fp_slice(
                                &buf[local_i * coset_sz..(local_i + 1) * coset_sz],
                                &mut packed,
                            );
                            *dst = hash_leaf_hw(0x01, &packed);
                        }
                    }
                });
            }
        });
    } else {
        let mut buf = vec![Fp::ZERO; chunk_len];
        ntt_dif_fp_shifted_into(coeffs, Fp::ONE, &mut buf, &tw_mont);
        let chunk_sz = (leaves_per_chunk + n_threads - 1) / n_threads;
        let buf_ref = &buf;
        thread::scope(|s| {
            for (t_idx, h_chunk) in leaf_hashes.chunks_mut(chunk_sz).enumerate() {
                let start = t_idx * chunk_sz;
                s.spawn(move || {
                    let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
                    for (off, dst) in h_chunk.iter_mut().enumerate() {
                        let local_i = start + off;
                        packed.clear();
                        pack_fp_slice(
                            &buf_ref[local_i * coset_sz..(local_i + 1) * coset_sz],
                            &mut packed,
                        );
                        *dst = hash_leaf_hw(0x01, &packed);
                    }
                });
            }
        });
    }
    drop(tw_mont);
    OctopusMerkleTree::from_leaf_hashes(leaf_hashes, digest_bytes)
}

/// Streaming Sub-Coset Extension-Field (`E: ExtField`) WHIR Commitment supporting ANY
/// `1 <= coset_count <= 127` disjoint cosets `3^c * H_{dom_base_log2}`!
fn commit_ext_multicoset_streaming<E: ExtField>(
    coeffs: &[E],
    dom_base_log2: u32,
    coset_count: usize,
    fold_k: u32,
    digest_bytes: usize,
) -> OctopusMerkleTree {
    assert!(dom_base_log2 <= 24 && (1..=127).contains(&coset_count));
    let coset_sz = 1usize << fold_k;
    let leaves_per_coset = 1usize << (dom_base_log2 - fold_k);
    let total_leaves = coset_count * leaves_per_coset;
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    let coeffs_log2 = coeffs.len().next_power_of_two().trailing_zeros();
    let chunk_log2 = dom_base_log2.min(16).max(coeffs_log2).max(fold_k);
    let split_bits = dom_base_log2 - chunk_log2;
    let num_chunks = 1usize << split_bits;
    let total_chunks = coset_count * num_chunks;
    let chunk_len = 1usize << chunk_log2;
    let leaves_per_chunk = chunk_len / coset_sz;
    let w_sub = Fp::two_adic_root(dom_base_log2);

    let tw_mont = build_twiddles_mont(chunk_log2);
    let mut leaf_hashes = vec![[0u8; 32]; total_leaves];

    if total_chunks >= 2 {
        let active_threads = n_threads.min(total_chunks);
        let chunks_per_thread = (total_chunks + active_threads - 1) / active_threads;
        let leaves_per_thread = chunks_per_thread * leaves_per_chunk;
        let tw_ref = &tw_mont;
        let alpha_cosets: Vec<Fp> = (0..coset_count)
            .map(|c| if c == 0 { Fp::ONE } else { Fp(KOALA_W).pow(c as u64) })
            .collect();
        let b_shifts: Vec<Fp> = (0..num_chunks)
            .map(|b| {
                let b_rev = if split_bits == 0 { 0 } else { bit_reverse(b, split_bits) };
                w_sub.pow(b_rev as u64)
            })
            .collect();
        let alpha_ref = &alpha_cosets;
        let b_ref = &b_shifts;
        thread::scope(|s| {
            for (t_idx, h_thread) in leaf_hashes
                .chunks_mut(leaves_per_thread)
                .enumerate()
            {
                let start_chunk = t_idx * chunks_per_thread;
                s.spawn(move || {
                    let mut buf = vec![E::ZERO; chunk_len];
                    let mut packed = Vec::with_capacity((coset_sz * E::DEG * 31 + 7) / 8);
                    for (local_ch, h_chunk) in h_thread.chunks_exact_mut(leaves_per_chunk).enumerate() {
                        let global_ch = start_chunk + local_ch;
                        let c = global_ch / num_chunks;
                        let b = global_ch % num_chunks;
                        let shift = alpha_ref[c] * b_ref[b];
                        ntt_dif_ext_shifted_serial(coeffs, shift, &mut buf, tw_ref);
                        for (local_i, dst) in h_chunk.iter_mut().enumerate() {
                            packed.clear();
                            pack_ext_slice(
                                &buf[local_i * coset_sz..(local_i + 1) * coset_sz],
                                &mut packed,
                            );
                            *dst = hash_leaf_hw(0x02, &packed);
                        }
                    }
                });
            }
        });
    } else {
        let mut buf = vec![E::ZERO; chunk_len];
        ntt_dif_ext_shifted_into(coeffs, Fp::ONE, &mut buf, &tw_mont);
        let chunk_sz = (leaves_per_chunk + n_threads - 1) / n_threads;
        let buf_ref = &buf;
        thread::scope(|s| {
            for (t_idx, h_chunk) in leaf_hashes.chunks_mut(chunk_sz).enumerate() {
                let start = t_idx * chunk_sz;
                s.spawn(move || {
                    let mut packed = Vec::with_capacity((coset_sz * E::DEG * 31 + 7) / 8);
                    for (off, dst) in h_chunk.iter_mut().enumerate() {
                        let local_i = start + off;
                        packed.clear();
                        pack_ext_slice(
                            &buf_ref[local_i * coset_sz..(local_i + 1) * coset_sz],
                            &mut packed,
                        );
                        *dst = hash_leaf_hw(0x02, &packed);
                    }
                });
            }
        });
    }
    drop(tw_mont);
    OctopusMerkleTree::from_leaf_hashes(leaf_hashes, digest_bytes)
}

/// Parallel on-demand evaluation of ONLY the queried Round-0 `Fp` cosets directly from `coeffs`.
fn eval_queried_cosets_fp(
    coeffs: &[Fp],
    sorted_idx: &[usize],
    dom_base_log2: u32,
    coset_count: usize,
    fold_k: u32,
) -> Vec<Vec<Fp>> {
    if sorted_idx.len() <= 2 || coeffs.len() < 32768 {
        return sorted_idx
            .iter()
            .map(|&idx| eval_bitrev_coset_fp_multi(coeffs, idx, dom_base_log2, coset_count, fold_k))
            .collect();
    }
    let mut out = vec![Vec::new(); sorted_idx.len()];
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8).min(sorted_idx.len());
    let chunk = (sorted_idx.len() + n_threads - 1) / n_threads;
    thread::scope(|s| {
        for (idx_ch, out_ch) in sorted_idx.chunks(chunk).zip(out.chunks_mut(chunk)) {
            s.spawn(move || {
                for (&idx, dst) in idx_ch.iter().zip(out_ch.iter_mut()) {
                    *dst = eval_bitrev_coset_fp_multi(coeffs, idx, dom_base_log2, coset_count, fold_k);
                }
            });
        }
    });
    out
}

/// On-demand evaluation of ONLY the queried Round 1+ `E: ExtField` cosets directly from `coeffs`.
fn eval_queried_cosets_ext<E: ExtField>(
    coeffs: &[E],
    sorted_idx: &[usize],
    dom_base_log2: u32,
    coset_count: usize,
    fold_k: u32,
) -> Vec<Vec<E>> {
    if sorted_idx.len() <= 2 || coeffs.len() < 4096 {
        return sorted_idx
            .iter()
            .map(|&idx| eval_bitrev_coset_ext_multi(coeffs, idx, dom_base_log2, coset_count, fold_k))
            .collect();
    }
    let mut out = vec![Vec::new(); sorted_idx.len()];
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8).min(sorted_idx.len());
    let chunk = (sorted_idx.len() + n_threads - 1) / n_threads;
    thread::scope(|s| {
        for (idx_ch, out_ch) in sorted_idx.chunks(chunk).zip(out.chunks_mut(chunk)) {
            s.spawn(move || {
                for (&idx, dst) in idx_ch.iter().zip(out_ch.iter_mut()) {
                    *dst = eval_bitrev_coset_ext_multi(coeffs, idx, dom_base_log2, coset_count, fold_k);
                }
            });
        }
    });
    out
}

// ============================================================================
// Binary Proof Format & Exact Serialization / Deserialization
// ============================================================================

struct ProofWriter {
    buf: Vec<u8>,
}

impl ProofWriter {
    fn new() -> Self { Self { buf: Vec::with_capacity(64 * 1024) } }
    fn push_u32(&mut self, v: u32) { self.buf.extend_from_slice(&v.to_le_bytes()); }
    fn push_u64(&mut self, v: u64) { self.buf.extend_from_slice(&v.to_le_bytes()); }
    fn push_bytes(&mut self, b: &[u8]) { self.buf.extend_from_slice(b); }
    fn push_fp(&mut self, elems: &[Fp]) { pack_fp_slice(elems, &mut self.buf); }
    fn push_ext<E: ExtField>(&mut self, elems: &[E]) { pack_ext_slice(elems, &mut self.buf); }
}

struct ProofReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> ProofReader<'a> {
    fn new(buf: &'a [u8]) -> Self { Self { buf, pos: 0 } }
    fn read_u32(&mut self) -> Result<u32, &'static str> {
        let end = self.pos.checked_add(4).ok_or("eof u32")?;
        if end > self.buf.len() { return Err("eof u32"); }
        let v = u32::from_le_bytes(self.buf[self.pos..end].try_into().unwrap());
        self.pos = end;
        Ok(v)
    }
    fn read_u64(&mut self) -> Result<u64, &'static str> {
        let end = self.pos.checked_add(8).ok_or("eof u64")?;
        if end > self.buf.len() { return Err("eof u64"); }
        let v = u64::from_le_bytes(self.buf[self.pos..end].try_into().unwrap());
        self.pos = end;
        Ok(v)
    }
    fn read_bytes(&mut self, len: usize) -> Result<&'a [u8], &'static str> {
        let end = self.pos.checked_add(len).ok_or("eof bytes")?;
        if end > self.buf.len() { return Err("eof bytes"); }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn read_fp(&mut self, count: usize) -> Result<Vec<Fp>, &'static str> {
        let (v, used) = unpack_fp_slice(&self.buf[self.pos..], count).ok_or("bad packed fp")?;
        self.pos += used;
        Ok(v)
    }
    fn read_ext<E: ExtField>(&mut self, count: usize) -> Result<Vec<E>, &'static str> {
        let (v, used) = unpack_ext_slice::<E>(&self.buf[self.pos..], count).ok_or("bad packed ext")?;
        self.pos += used;
        Ok(v)
    }
    fn ensure_eof(&self) -> Result<(), &'static str> {
        if self.pos != self.buf.len() { Err("trailing proof bytes") } else { Ok(()) }
    }
}

// ============================================================================
// REAL WHIR COMMIT, VALIDATION, TRANSCRIPT BINDING & GENERIC MIXED-FIELD PROVER/VERIFIER
// ============================================================================

/// Commit to a base-field multilinear witness polynomial `coeffs` (`len = 2^cfg.num_vars`)
/// using streaming multi-coset evaluation (supports both power-of-2 and half-step `H_23` multi-cosets!).
pub fn whir_commit(cfg: &WhirConfig, coeffs: &[Fp]) -> (OctopusMerkleTree, [u8; 32]) {
    assert_eq!(coeffs.len(), 1usize << cfg.num_vars);
    let (dom_base_log2, coset_count) = cfg.round_domain(0, cfg.num_vars);
    let tree0 = commit_fp_multicoset_streaming(
        coeffs,
        dom_base_log2,
        coset_count,
        cfg.fold_ks[0],
        cfg.digest_bytes,
    );
    let root0 = tree0.root();
    (tree0, root0)
}

/// Validate `WhirConfig` (and optional `StrictSksSchedule`) invariants cleanly before verification!
pub fn validate_whir_config(cfg: &WhirConfig, z_len: usize) -> Result<(), &'static str> {
    let num_rounds = cfg.fold_ks.len();
    if num_rounds == 0 || num_rounds > 16 {
        return Err("whir: num_rounds must be in 1..=16");
    }
    if cfg.digest_bytes == 0 || cfg.digest_bytes > 32 {
        return Err("whir: digest_bytes must be in 1..=32");
    }
    if cfg.ood_samples > 32 {
        return Err("whir: ood_samples exceeds maximum 32");
    }
    if cfg.inv_rate_log2s.len() != num_rounds
        || cfg.queries.len() != num_rounds
        || cfg.pow_bits.len() != num_rounds
    {
        return Err("whir: config schedule vector lengths must match fold_ks.len()");
    }
    if z_len != cfg.num_vars as usize {
        return Err("whir: z.len() must equal cfg.num_vars");
    }
    if cfg.num_vars >= usize::BITS {
        return Err("whir: num_vars exceeds usize bit width");
    }
    if let Some(ref s) = cfg.sks {
        if s.dom_base_log2s.len() != num_rounds
            || s.coset_counts.len() != num_rounds
            || s.bchks_ms.len() != num_rounds
            || s.fold_ts.len() != num_rounds
            || s.shift_ts.len() != num_rounds
            || s.query_t_effs.len() != num_rounds
            || s.k_branches.len() != num_rounds
            || s.query_p_pows.len() != num_rounds
        {
            return Err("whir: sks schedule lengths must match fold_ks.len()");
        }
        if !matches!((s.ext_gkr_deg, s.ext_pcs_deg), (5, 5) | (5, 6) | (6, 7)) {
            return Err("whir: unsupported (ext_gkr_deg, ext_pcs_deg) pair");
        }
        let max_t = Transcript::MAX_SKS_STEPS;
        if s.sc9_t > max_t
            || s.sc5_t > max_t
            || s.sc3_t > max_t
            || s.sc2_gkr_t > max_t
            || s.sc2_pcs_t > max_t
            || s.logup_t > max_t
            || s.batch_t > max_t
        {
            return Err("whir: sks scalar chain length exceeds MAX_SKS_STEPS");
        }
    }
    let mut total_folded: u32 = 0;
    let mut cur_vars = cfg.num_vars;
    for r in 0..num_rounds {
        let k = cfg.fold_ks[r];
        if k == 0 || k >= usize::BITS {
            return Err("whir: fold_k out of bounds");
        }
        if cfg.queries[r] == 0 || cfg.queries[r] > 512 {
            return Err("whir: queries must be in 1..=512");
        }
        if cfg.pow_bits[r] > 64 {
            return Err("whir: pow_bits exceeds 64");
        }
        if let Some(ref s) = cfg.sks {
            let db = s.dom_base_log2s[r];
            let cc = s.coset_counts[r];
            if db > 24 || db <= k || db != cur_vars.saturating_add(cfg.inv_rate_log2s[r]) {
                return Err("whir: sks dom_base_log2 out of bounds or mismatched with cur_vars + base_rate");
            }
            if cc == 0 || cc > 127 {
                return Err("whir: sks coset_count must be in 1..=127");
            }
            if s.bchks_ms[r] < 3 || s.bchks_ms[r] > 1024 {
                return Err("whir: sks bchks_m must be in 3..=1024");
            }
            if s.fold_ts[r].len() != k as usize {
                return Err("whir: sks fold_ts[r].len() must equal fold_ks[r]");
            }
            if s.k_branches[r] == 0 || s.k_branches[r] > 64 {
                return Err("whir: sks k_branches must be in 1..=64");
            }
            let max_eff = Transcript::MAX_SKS_STEPS.saturating_mul(s.k_branches[r] as u64);
            if s.fold_ts[r].iter().any(|&t| t > max_eff)
                || s.shift_ts[r] > max_eff
                || s.query_t_effs[r] > max_eff
            {
                return Err("whir: sks round chain length exceeds MAX_SKS_STEPS * k_branches");
            }
            if s.query_p_pows[r] == 0 {
                return Err("whir: sks query_p_pows must be >= 1");
            }
        } else {
            let dom_log2 = cur_vars
                .checked_add(cfg.inv_rate_log2s[r])
                .ok_or("whir: domain_log2 overflow")?;
            let height = dom_log2
                .checked_sub(k)
                .ok_or("whir: domain_log2 < fold_k")?;
            if height >= usize::BITS || dom_log2 > 30 {
                return Err("whir: domain/tree height out of bounds");
            }
        }
        total_folded = total_folded
            .checked_add(k)
            .ok_or("whir: fold_ks sum overflow")?;
        cur_vars = cur_vars
            .checked_sub(k)
            .ok_or("whir: sum(fold_ks) >= num_vars")?;
    }
    if total_folded >= cfg.num_vars {
        return Err("whir: sum(fold_ks) must be < num_vars");
    }
    if cur_vars >= 24 {
        return Err("whir: final polynomial degree too large");
    }
    Ok(())
}

/// Absorb complete `WhirConfig` (and optional `StrictSksSchedule`) into the Fiat-Shamir transcript!
pub(crate) fn absorb_whir_config(tr: &mut Transcript, cfg: &WhirConfig) {
    let mut buf = Vec::with_capacity(64);
    buf.extend_from_slice(&cfg.num_vars.to_le_bytes());
    buf.extend_from_slice(&(cfg.digest_bytes as u32).to_le_bytes());
    buf.extend_from_slice(&(cfg.ood_samples as u32).to_le_bytes());
    buf.extend_from_slice(&(cfg.fold_ks.len() as u32).to_le_bytes());
    for &k in &cfg.fold_ks {
        buf.extend_from_slice(&k.to_le_bytes());
    }
    for &r in &cfg.inv_rate_log2s {
        buf.extend_from_slice(&r.to_le_bytes());
    }
    for &q in &cfg.queries {
        buf.extend_from_slice(&(q as u32).to_le_bytes());
    }
    for &p in &cfg.pow_bits {
        buf.extend_from_slice(&p.to_le_bytes());
    }
    tr.absorb_bytes(0x05, &buf);

    if let Some(ref s) = cfg.sks {
        let mut sbuf = Vec::with_capacity(256);
        sbuf.extend_from_slice(&s.ext_gkr_deg.to_le_bytes());
        sbuf.extend_from_slice(&s.ext_pcs_deg.to_le_bytes());
        sbuf.extend_from_slice(&s.sc9_t.to_le_bytes());
        sbuf.extend_from_slice(&s.sc5_t.to_le_bytes());
        sbuf.extend_from_slice(&s.sc3_t.to_le_bytes());
        sbuf.extend_from_slice(&s.sc2_gkr_t.to_le_bytes());
        sbuf.extend_from_slice(&s.sc2_pcs_t.to_le_bytes());
        sbuf.extend_from_slice(&s.logup_t.to_le_bytes());
        sbuf.extend_from_slice(&s.batch_t.to_le_bytes());
        for &db in &s.dom_base_log2s {
            sbuf.extend_from_slice(&db.to_le_bytes());
        }
        for &cc in &s.coset_counts {
            sbuf.extend_from_slice(&(cc as u32).to_le_bytes());
        }
        for &m in &s.bchks_ms {
            sbuf.extend_from_slice(&m.to_le_bytes());
        }
        for fts in &s.fold_ts {
            sbuf.extend_from_slice(&(fts.len() as u32).to_le_bytes());
            for &t in fts {
                sbuf.extend_from_slice(&t.to_le_bytes());
            }
        }
        for &st in &s.shift_ts {
            sbuf.extend_from_slice(&st.to_le_bytes());
        }
        for &qt in &s.query_t_effs {
            sbuf.extend_from_slice(&qt.to_le_bytes());
        }
        for &kb in &s.k_branches {
            sbuf.extend_from_slice(&kb.to_le_bytes());
        }
        for &pp in &s.query_p_pows {
            sbuf.extend_from_slice(&pp.to_le_bytes());
        }
        tr.absorb_bytes(0x07, &sbuf);
    }
}

/// Sample a uniform OOD evaluation point `z ∈ E \ F_p` (strictly disjoint from evaluation domain `L ⊂ F_p`!).
#[inline]
pub(crate) fn challenge_ood_ext<E: ExtField>(tr: &mut Transcript) -> E {
    loop {
        let z = tr.challenge_ext::<E>();
        if !z.is_base_field() {
            return z;
        }
    }
}

#[inline]
pub(crate) fn challenge_ood_fp5(tr: &mut Transcript) -> Fp5 {
    challenge_ood_ext::<Fp5>(tr)
}

/// Extra linear constraint batched directly into WHIR Round 0.
pub enum WhirExtraProve<'a, G: ExtField> {
    None,
    Sparse(&'a [(usize, G)], G),
    Dense(&'a [G], G),
}

/// Generic Mixed-Field Chained-Transcript WHIR Prover (`G = E_gkr`, `P = E_pcs`)!
pub fn whir_prove_chained_mixed<G: ExtField, P: ExtField>(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[G],
    claimed_v: G,
    extra_sparse: Option<(&[(usize, G)], G)>,
) -> (Vec<u8>, WhirBenchResult) {
    let extra = match extra_sparse {
        Some((t, v)) => WhirExtraProve::Sparse(t, v),
        None => WhirExtraProve::None,
    };
    whir_prove_chained_mixed_extra::<G, P>(cfg, tr, coeffs0, tree0, z, claimed_v, extra)
}

/// Fused-Linear Mixed-Field WHIR Prover (SC3-Fusion: folds dense `M` directly into WHIR Round 0!).
pub fn whir_prove_chained_mixed_dense<G: ExtField, P: ExtField>(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[G],
    claimed_v: G,
    m_dense: &[G],
    target_lin: G,
) -> (Vec<u8>, WhirBenchResult) {
    whir_prove_chained_mixed_extra::<G, P>(
        cfg,
        tr,
        coeffs0,
        tree0,
        z,
        claimed_v,
        WhirExtraProve::Dense(m_dense, target_lin),
    )
}

fn whir_prove_chained_mixed_extra<G: ExtField, P: ExtField>(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[G],
    claimed_v: G,
    extra: WhirExtraProve<'_, G>,
) -> (Vec<u8>, WhirBenchResult) {
    let t_prove = Instant::now();
    let num_rounds = cfg.fold_ks.len();
    assert!(num_rounds >= 1);
    assert_eq!(cfg.ext_gkr_deg() as usize, G::DEG);
    assert_eq!(cfg.ext_pcs_deg() as usize, P::DEG);

    absorb_whir_config(tr, cfg);
    let root0 = tree0.root();
    tr.absorb_bytes(0x02, &root0[0..cfg.digest_bytes]);
    for &zi in z {
        tr.absorb_ext(0x03, zi);
    }
    tr.absorb_ext(0x04, claimed_v);

    let mut w_out = ProofWriter::new();
    let mut merkle_bytes_total = 0usize;
    let mut leaf_bytes_total = 0usize;
    let mut sumcheck_ood_bytes_total = 0usize;
    let mut unique_queries_per_round = Vec::with_capacity(num_rounds);
    let mut siblings_per_round = Vec::with_capacity(num_rounds);

    let extra_val_opt: Option<G> = match extra {
        WhirExtraProve::None => None,
        WhirExtraProve::Sparse(_, v) | WhirExtraProve::Dense(_, v) => Some(v),
    };

    let mut cur_coeffs: Vec<P> = coeffs0.iter().map(|&c| P::from_fp(c)).collect();
    let nt = thread::available_parallelism().map(|n| n.get()).unwrap_or(8).min(18);
    let (mut cur_weight, mut cur_sum): (Vec<P>, P) = if G::DEG == P::DEG {
        let z_p: Vec<P> = z.iter().map(|x| P::from_coeffs(x.coeffs())).collect();
        let mut cw = build_pow_eq_table(&z_p);
        let mut cs_val = P::from_coeffs(claimed_v.coeffs());
        if let Some(extra_val) = extra_val_opt {
            tr.absorb_ext(0x06, extra_val);
            if let Some(ref s) = cfg.sks {
                tr.sks_stretch(s.sc2_gkr_t, 1);
            }
            let gamma_extra = tr.challenge_ext::<P>();
            match extra {
                WhirExtraProve::Sparse(terms, _) => {
                    for &(idx, coeff) in terms {
                        cw[idx] += gamma_extra * P::from_coeffs(coeff.coeffs());
                    }
                }
                WhirExtraProve::Dense(m_dense, _) => {
                    assert_eq!(m_dense.len(), cw.len());
                    if cw.len() >= 8192 {
                        let chunk = (cw.len() + nt - 1) / nt;
                        thread::scope(|sc| {
                            for (dst, src) in cw.chunks_mut(chunk).zip(m_dense.chunks(chunk)) {
                                sc.spawn(move || {
                                    for (d, &m) in dst.iter_mut().zip(src.iter()) {
                                        if m != G::ZERO {
                                            *d += gamma_extra * P::from_coeffs(m.coeffs());
                                        }
                                    }
                                });
                            }
                        });
                    } else {
                        for (d, &m) in cw.iter_mut().zip(m_dense.iter()) {
                            if m != G::ZERO {
                                *d += gamma_extra * P::from_coeffs(m.coeffs());
                            }
                        }
                    }
                }
                WhirExtraProve::None => unreachable!(),
            }
            cs_val += gamma_extra * P::from_coeffs(extra_val.coeffs());
        }
        (cw, cs_val)
    } else {
        // Mixed-Field (`G != P`, e.g., `Fp5 -> Fp6` or `Fp6 -> Fp7`):
        let (gamma_extra, combined_g) = if let Some(extra_val) = extra_val_opt {
            tr.absorb_ext(0x06, extra_val);
            if let Some(ref s) = cfg.sks {
                tr.sks_stretch(s.sc2_gkr_t, 1);
            }
            let ge = tr.challenge_ext::<G>();
            (ge, claimed_v + ge * extra_val)
        } else {
            (G::ZERO, claimed_v)
        };
        if let Some(ref s) = cfg.sks {
            tr.sks_stretch(s.batch_t, 1);
        }
        let gamma_mix = tr.challenge_ext::<P>();
        let mut gmix_pows = Vec::with_capacity(G::DEG);
        let mut cur_gp = P::ONE;
        for _ in 0..G::DEG {
            gmix_pows.push(cur_gp);
            cur_gp *= gamma_mix;
        }
        let w_g = build_pow_eq_table(z);
        let n_w = w_g.len();
        let mut cw = vec![P::ZERO; n_w];
        let mut u_basis = Vec::with_capacity(G::DEG);
        for b in 0..G::DEG {
            let mut c = [Fp::ZERO; 7];
            c[b] = Fp::ONE;
            let eb = G::from_coeffs(&c[..G::DEG]);
            u_basis.push(lift_and_mix(gamma_extra * eb, &gmix_pows));
        }
        match extra {
            WhirExtraProve::Dense(m_dense, _) => {
                assert_eq!(m_dense.len(), n_w);
                if n_w >= 8192 {
                    let chunk = (n_w + nt - 1) / nt;
                    let gp_ref = &gmix_pows;
                    let ub_ref = &u_basis;
                    thread::scope(|sc| {
                        for ((dst_ch, src_ch), m_ch) in cw
                            .chunks_mut(chunk)
                            .zip(w_g.chunks(chunk))
                            .zip(m_dense.chunks(chunk))
                        {
                            sc.spawn(move || {
                                for ((d, &s), &m) in dst_ch.iter_mut().zip(src_ch.iter()).zip(m_ch.iter()) {
                                    let mut val = lift_and_mix(s, gp_ref);
                                    if m != G::ZERO {
                                        val += apply_lift_basis(m, ub_ref);
                                    }
                                    *d = val;
                                }
                            });
                        }
                    });
                } else {
                    for ((d, &s), &m) in cw.iter_mut().zip(w_g.iter()).zip(m_dense.iter()) {
                        let mut val = lift_and_mix(s, &gmix_pows);
                        if m != G::ZERO {
                            val += apply_lift_basis(m, &u_basis);
                        }
                        *d = val;
                    }
                }
            }
            WhirExtraProve::Sparse(terms, _) => {
                if n_w >= 8192 {
                    let chunk = (n_w + nt - 1) / nt;
                    let gp_ref = &gmix_pows;
                    thread::scope(|sc| {
                        for (dst_ch, src_ch) in cw.chunks_mut(chunk).zip(w_g.chunks(chunk)) {
                            sc.spawn(move || {
                                for (d, &s) in dst_ch.iter_mut().zip(src_ch.iter()) {
                                    *d = lift_and_mix(s, gp_ref);
                                }
                            });
                        }
                    });
                } else {
                    for (d, &s) in cw.iter_mut().zip(w_g.iter()) {
                        *d = lift_and_mix(s, &gmix_pows);
                    }
                }
                for &(idx, coeff) in terms {
                    cw[idx] += apply_lift_basis(coeff, &u_basis);
                }
            }
            WhirExtraProve::None => {
                if n_w >= 8192 {
                    let chunk = (n_w + nt - 1) / nt;
                    let gp_ref = &gmix_pows;
                    thread::scope(|sc| {
                        for (dst_ch, src_ch) in cw.chunks_mut(chunk).zip(w_g.chunks(chunk)) {
                            sc.spawn(move || {
                                for (d, &s) in dst_ch.iter_mut().zip(src_ch.iter()) {
                                    *d = lift_and_mix(s, gp_ref);
                                }
                            });
                        }
                    });
                } else {
                    for (d, &s) in cw.iter_mut().zip(w_g.iter()) {
                        *d = lift_and_mix(s, &gmix_pows);
                    }
                }
            }
        }
        let cs_val = lift_and_mix(combined_g, &gmix_pows);
        (cw, cs_val)
    };

    let mut cur_vars = cfg.num_vars;
    let (dom0_base, cosets0) = cfg.round_domain(0, cur_vars);

    enum PrevCodeword<'a, P: ExtField> {
        BaseFp(&'a [Fp], &'a OctopusMerkleTree, u32, usize, u32), // (coeffs, tree, dom_base, cosets, fold_k)
        Ext(Vec<P>, OctopusMerkleTree, u32, usize, u32),
    }
    let mut prev_cw: PrevCodeword<'_, P> =
        PrevCodeword::BaseFp(coeffs0, tree0, dom0_base, cosets0, cfg.fold_ks[0]);

    // Round 0 initial sumcheck (folds first `k_0` variables)
    let mut prev_alphas = {
        let mut sc_polys = Vec::with_capacity(cfg.fold_ks[0] as usize);
        let (fts, sc2_min, kb) = match &cfg.sks {
            Some(s) => (Some(s.fold_ts[0].as_slice()), s.sc2_pcs_t, s.k_branches[0]),
            None => (None, 1, 1),
        };
        let alphas = run_sumcheck_rounds(
            &mut cur_coeffs,
            &mut cur_weight,
            &mut cur_sum,
            cfg.fold_ks[0],
            fts,
            sc2_min,
            kb,
            tr,
            &mut sc_polys,
        );
        let flat: Vec<P> = sc_polys.iter().flat_map(|&(a, b)| [a, b]).collect();
        let before = w_out.buf.len();
        w_out.push_ext(&flat);
        sumcheck_ood_bytes_total += w_out.buf.len() - before;
        cur_vars -= cfg.fold_ks[0];
        alphas
    };

    // Intermediate folding rounds `r = 1 .. num_rounds`
    for r in 1..num_rounds {
        let (dom_base_r, cosets_r) = cfg.round_domain(r, cur_vars);
        let coeffs_r_saved = cur_coeffs.clone();
        let tree_r = commit_ext_multicoset_streaming(
            &cur_coeffs,
            dom_base_r,
            cosets_r,
            cfg.fold_ks[r],
            cfg.digest_bytes,
        );
        let root_r = tree_r.root();

        let before_meta = w_out.buf.len();
        w_out.push_bytes(&root_r[0..cfg.digest_bytes]);
        tr.absorb_bytes(0x20, &root_r[0..cfg.digest_bytes]);

        // OOD samples on current folded polynomial `cur_coeffs` (strictly in `P \ F_p`!)
        let mut ood_pts = Vec::with_capacity(cfg.ood_samples);
        let mut ood_vals = Vec::with_capacity(cfg.ood_samples);
        for _ in 0..cfg.ood_samples {
            let z_ood = challenge_ood_ext::<P>(tr);
            let v_ood = eval_univariate_ext(&cur_coeffs, z_ood);
            ood_pts.push(z_ood);
            ood_vals.push(v_ood);
        }
        w_out.push_ext(&ood_vals);
        for &v in &ood_vals {
            tr.absorb_ext(0x21, v);
        }

        // PoW Grinding or Nested State-Salted `SKS-FS` + Continuous Threshold PoW!
        let pow_nonce = if let Some(ref s) = cfg.sks {
            tr.sks_grind_pow(s.query_t_effs[r - 1], s.k_branches[r - 1], s.query_p_pows[r - 1])
        } else {
            tr.grind_pow(cfg.pow_bits[r - 1])
        };
        w_out.push_u64(pow_nonce);
        sumcheck_ood_bytes_total += w_out.buf.len() - before_meta;

        let (shift_pts, shift_vals) = match &prev_cw {
            PrevCodeword::BaseFp(coeffs_p, tree_p, db_p, cc_p, k_p) => {
                let raw_idx = tr.challenge_indices_mod(cfg.queries[r - 1], tree_p.num_leaves);
                let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
                unique_queries_per_round.push(sorted_idx.len());
                siblings_per_round.push(n_sib);

                let coset_sz = 1usize << *k_p;
                let queried_leaves = eval_queried_cosets_fp(coeffs_p, &sorted_idx, *db_p, *cc_p, *k_p);
                let before_l = w_out.buf.len();
                let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
                let mut s_pts = Vec::with_capacity(sorted_idx.len());
                let mut s_vals = Vec::with_capacity(sorted_idx.len());
                for (&idx, slice) in sorted_idx.iter().zip(queried_leaves.iter()) {
                    all_leaf_elems.extend_from_slice(slice);
                    let as_ext: Vec<P> = slice.iter().map(|&x| P::from_fp(x)).collect();
                    let (folded_val, y_pt) =
                        fold_bitrev_coset_ext_multi(&as_ext, idx, *db_p, *cc_p, &prev_alphas);
                    s_pts.push(P::from_fp(y_pt));
                    s_vals.push(folded_val);
                }
                w_out.push_fp(&all_leaf_elems);
                leaf_bytes_total += w_out.buf.len() - before_l;

                let before_m = w_out.buf.len();
                w_out.push_u32(sib_bytes.len() as u32);
                w_out.push_bytes(&sib_bytes);
                merkle_bytes_total += w_out.buf.len() - before_m;
                (s_pts, s_vals)
            }
            PrevCodeword::Ext(coeffs_p, tree_p, db_p, cc_p, k_p) => {
                let raw_idx = tr.challenge_indices_mod(cfg.queries[r - 1], tree_p.num_leaves);
                let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
                unique_queries_per_round.push(sorted_idx.len());
                siblings_per_round.push(n_sib);

                let coset_sz = 1usize << *k_p;
                let queried_leaves = eval_queried_cosets_ext(coeffs_p, &sorted_idx, *db_p, *cc_p, *k_p);
                let before_l = w_out.buf.len();
                let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
                let mut s_pts = Vec::with_capacity(sorted_idx.len());
                let mut s_vals = Vec::with_capacity(sorted_idx.len());
                for (&idx, slice) in sorted_idx.iter().zip(queried_leaves.iter()) {
                    all_leaf_elems.extend_from_slice(slice);
                    let (folded_val, y_pt) =
                        fold_bitrev_coset_ext_multi(slice, idx, *db_p, *cc_p, &prev_alphas);
                    s_pts.push(P::from_fp(y_pt));
                    s_vals.push(folded_val);
                }
                w_out.push_ext(&all_leaf_elems);
                leaf_bytes_total += w_out.buf.len() - before_l;

                let before_m = w_out.buf.len();
                w_out.push_u32(sib_bytes.len() as u32);
                w_out.push_bytes(&sib_bytes);
                merkle_bytes_total += w_out.buf.len() - before_m;
                (s_pts, s_vals)
            }
        };

        for &val in &shift_vals {
            tr.absorb_ext(0x22, val);
        }

        // Batch all OOD + STIR shift constraints into running sumcheck:
        // - Strict-QROM (`sks = Some`): ONE `shift_ts[r]` SKS-FS stretch + INDEPENDENT affine scalars
        //   (exact BCHKS25 Thm 1.5 affine-space MCA, zero power-curve blowup!).
        // - Legacy (`sks = None`): powers `gamma, gamma^2, ...`
        if let Some(ref s) = cfg.sks {
            if s.shift_ts[r] > 1 {
                tr.sks_stretch(s.shift_ts[r], s.k_branches[r]);
            }
            for (&pt, &val) in ood_pts.iter().zip(ood_vals.iter()) {
                let g_i = tr.challenge_ext::<P>();
                add_univariate_weight(&mut cur_weight, pt, g_i);
                cur_sum += g_i * val;
            }
            for (&pt, &val) in shift_pts.iter().zip(shift_vals.iter()) {
                let g_i = tr.challenge_ext::<P>();
                add_univariate_weight(&mut cur_weight, pt, g_i);
                cur_sum += g_i * val;
            }
        } else {
            let gamma = tr.challenge_ext::<P>();
            let mut g_pow = gamma;
            for (&pt, &val) in ood_pts.iter().zip(ood_vals.iter()) {
                add_univariate_weight(&mut cur_weight, pt, g_pow);
                cur_sum += g_pow * val;
                g_pow *= gamma;
            }
            for (&pt, &val) in shift_pts.iter().zip(shift_vals.iter()) {
                add_univariate_weight(&mut cur_weight, pt, g_pow);
                cur_sum += g_pow * val;
                g_pow *= gamma;
            }
        }

        // Next `k_r` sumcheck rounds on `(cur_coeffs, cur_weight)`
        let mut sc_polys = Vec::with_capacity(cfg.fold_ks[r] as usize);
        let (fts, sc2_min, kb) = match &cfg.sks {
            Some(s) => (Some(s.fold_ts[r].as_slice()), s.sc2_pcs_t, s.k_branches[r]),
            None => (None, 1, 1),
        };
        prev_alphas = run_sumcheck_rounds(
            &mut cur_coeffs,
            &mut cur_weight,
            &mut cur_sum,
            cfg.fold_ks[r],
            fts,
            sc2_min,
            kb,
            tr,
            &mut sc_polys,
        );
        let flat: Vec<P> = sc_polys.iter().flat_map(|&(a, b)| [a, b]).collect();
        let before_sc = w_out.buf.len();
        w_out.push_ext(&flat);
        sumcheck_ood_bytes_total += w_out.buf.len() - before_sc;
        cur_vars -= cfg.fold_ks[r];

        prev_cw = PrevCodeword::Ext(coeffs_r_saved, tree_r, dom_base_r, cosets_r, cfg.fold_ks[r]);
    }

    // Final Round: send final small polynomial `cur_coeffs` directly in the clear!
    let before_fp = w_out.buf.len();
    w_out.push_ext(&cur_coeffs);
    let final_poly_bytes = w_out.buf.len() - before_fp;
    for &c in &cur_coeffs {
        tr.absorb_ext(0x30, c);
    }

    // Final PoW / Nested `SKS-FS` + STIR queries into the last committed Merkle tree (`prev_cw`)!
    let final_pow_nonce = if let Some(ref s) = cfg.sks {
        tr.sks_grind_pow(
            s.query_t_effs[num_rounds - 1],
            s.k_branches[num_rounds - 1],
            s.query_p_pows[num_rounds - 1],
        )
    } else {
        tr.grind_pow(cfg.pow_bits[num_rounds - 1])
    };
    let before_fp_pow = w_out.buf.len();
    w_out.push_u64(final_pow_nonce);
    sumcheck_ood_bytes_total += w_out.buf.len() - before_fp_pow;

    match &prev_cw {
        PrevCodeword::BaseFp(coeffs_p, tree_p, db_p, cc_p, k_p) => {
            let raw_idx = tr.challenge_indices_mod(cfg.queries[num_rounds - 1], tree_p.num_leaves);
            let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
            unique_queries_per_round.push(sorted_idx.len());
            siblings_per_round.push(n_sib);
            let coset_sz = 1usize << *k_p;
            let queried_leaves = eval_queried_cosets_fp(coeffs_p, &sorted_idx, *db_p, *cc_p, *k_p);
            let before_l = w_out.buf.len();
            let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
            for slice in &queried_leaves {
                all_leaf_elems.extend_from_slice(slice);
            }
            w_out.push_fp(&all_leaf_elems);
            leaf_bytes_total += w_out.buf.len() - before_l;
            let before_m = w_out.buf.len();
            w_out.push_u32(sib_bytes.len() as u32);
            w_out.push_bytes(&sib_bytes);
            merkle_bytes_total += w_out.buf.len() - before_m;
        }
        PrevCodeword::Ext(coeffs_p, tree_p, db_p, cc_p, k_p) => {
            let raw_idx = tr.challenge_indices_mod(cfg.queries[num_rounds - 1], tree_p.num_leaves);
            let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
            unique_queries_per_round.push(sorted_idx.len());
            siblings_per_round.push(n_sib);
            let coset_sz = 1usize << *k_p;
            let queried_leaves = eval_queried_cosets_ext(coeffs_p, &sorted_idx, *db_p, *cc_p, *k_p);
            let before_l = w_out.buf.len();
            let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
            for slice in &queried_leaves {
                all_leaf_elems.extend_from_slice(slice);
            }
            w_out.push_ext(&all_leaf_elems);
            leaf_bytes_total += w_out.buf.len() - before_l;
            let before_m = w_out.buf.len();
            w_out.push_u32(sib_bytes.len() as u32);
            w_out.push_bytes(&sib_bytes);
            merkle_bytes_total += w_out.buf.len() - before_m;
        }
    }

    zeroize_ext(&mut cur_coeffs);
    if let PrevCodeword::Ext(mut c_prev, _, _, _, _) = prev_cw {
        zeroize_ext(&mut c_prev);
    }

    let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;
    let proof_bytes = w_out.buf.len();
    (
        w_out.buf,
        WhirBenchResult {
            name: cfg.name,
            proof_bytes,
            merkle_bytes: merkle_bytes_total,
            leaf_bytes: leaf_bytes_total,
            sumcheck_ood_bytes: sumcheck_ood_bytes_total,
            final_poly_bytes,
            commit_ms: 0.0,
            prove_ms,
            verify_ms: 0.0,
            verifier_hashes: 0,
            unique_queries_per_round,
            siblings_per_round,
        },
    )
}

/// Independent Generic Mixed-Field Chained-Transcript WHIR Verifier (`G = E_gkr`, `P = E_pcs`)!
pub fn whir_verify_chained_mixed<G: ExtField, P: ExtField>(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    root0: &[u8; 32],
    z: &[G],
    claimed_v: G,
    extra_sparse: Option<(&[(usize, G)], G)>,
    proof_bytes: &[u8],
) -> Result<usize, &'static str> {
    let dummy_cb: fn(&[P], &[P], &[P]) -> P = |_, _, _| P::ZERO;
    let _ = dummy_cb;
    whir_verify_chained_mixed_inner::<G, P, fn(&[P], &[P], &[P]) -> P>(
        cfg, tr, root0, z, claimed_v, extra_sparse, None, proof_bytes,
    )
}

/// Fused-Linear Mixed-Field WHIR Verifier (SC3-Fusion: evaluates `<lift(gamma * M), eq(alphas)*final_coeffs>`
/// directly via `eval_extra(&all_alphas, &final_coeffs, &u_basis)` with ZERO `2^log_w` `eq_w` allocation!).
pub fn whir_verify_chained_mixed_fused<G, P, F>(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    root0: &[u8; 32],
    z: &[G],
    claimed_v: G,
    target_lin: G,
    eval_extra: F,
    proof_bytes: &[u8],
) -> Result<usize, &'static str>
where
    G: ExtField,
    P: ExtField,
    F: FnOnce(&[P], &[P], &[P]) -> P,
{
    whir_verify_chained_mixed_inner::<G, P, F>(
        cfg, tr, root0, z, claimed_v, None, Some((target_lin, eval_extra)), proof_bytes,
    )
}

fn whir_verify_chained_mixed_inner<G, P, F>(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    root0: &[u8; 32],
    z: &[G],
    claimed_v: G,
    extra_sparse: Option<(&[(usize, G)], G)>,
    mut extra_fused: Option<(G, F)>,
    proof_bytes: &[u8],
) -> Result<usize, &'static str>
where
    G: ExtField,
    P: ExtField,
    F: FnOnce(&[P], &[P], &[P]) -> P,
{
    validate_whir_config(cfg, z.len())?;
    if cfg.ext_gkr_deg() as usize != G::DEG || cfg.ext_pcs_deg() as usize != P::DEG {
        return Err("whir: extension degree mismatch");
    }
    let num_rounds = cfg.fold_ks.len();
    let mut rd = ProofReader::new(proof_bytes);
    absorb_whir_config(tr, cfg);
    tr.absorb_bytes(0x02, &root0[0..cfg.digest_bytes]);
    for &zi in z {
        tr.absorb_ext(0x03, zi);
    }
    tr.absorb_ext(0x04, claimed_v);

    let mut cur_vars = cfg.num_vars;
    let mut all_alphas: Vec<P> = Vec::with_capacity(cfg.num_vars as usize);
    let mut verifier_hashes = 0usize;

    enum ConstraintKind<G: ExtField, P: ExtField> {
        FullPoint(Vec<P>),
        MixedFullPoint { pt_g: Vec<G>, gmix_pows: Vec<P> },
        UnivariatePow(P),
        SparseTerms(Vec<(usize, P)>),
    }
    struct RecordedConstraint<G: ExtField, P: ExtField> {
        start_var: usize,
        coeff: P,
        kind: ConstraintKind<G, P>,
    }

    let extra_val_opt: Option<G> = match (&extra_sparse, &extra_fused) {
        (Some((_, v)), None) => Some(*v),
        (None, Some((v, _))) => Some(*v),
        (None, None) => None,
        (Some(_), Some(_)) => return Err("whir: cannot supply both sparse and fused extra"),
    };

    let mut constraints: Vec<RecordedConstraint<G, P>> = Vec::new();
    let mut fused_u_basis: Option<Vec<P>> = None;
    let mut cur_sum: P = if G::DEG == P::DEG {
        let z_p: Vec<P> = z.iter().map(|x| P::from_coeffs(x.coeffs())).collect();
        constraints.push(RecordedConstraint {
            start_var: 0,
            coeff: P::ONE,
            kind: ConstraintKind::FullPoint(z_p),
        });
        let mut cs_val = P::from_coeffs(claimed_v.coeffs());
        if let Some(extra_val) = extra_val_opt {
            tr.absorb_ext(0x06, extra_val);
            if let Some(ref s) = cfg.sks {
                tr.sks_stretch(s.sc2_gkr_t, 1);
            }
            let gamma_extra = tr.challenge_ext::<P>();
            if let Some((terms, _)) = extra_sparse {
                let terms_p: Vec<(usize, P)> = terms
                    .iter()
                    .map(|&(idx, c)| (idx, P::from_coeffs(c.coeffs())))
                    .collect();
                constraints.push(RecordedConstraint {
                    start_var: 0,
                    coeff: gamma_extra,
                    kind: ConstraintKind::SparseTerms(terms_p),
                });
            } else {
                let mut ub = Vec::with_capacity(G::DEG);
                for b in 0..G::DEG {
                    let mut c = [Fp::ZERO; 7];
                    c[b] = Fp::ONE;
                    ub.push(gamma_extra * P::from_coeffs(&c[..P::DEG]));
                }
                fused_u_basis = Some(ub);
            }
            cs_val += gamma_extra * P::from_coeffs(extra_val.coeffs());
        }
        cs_val
    } else {
        let (gamma_extra, combined_g) = if let Some(extra_val) = extra_val_opt {
            tr.absorb_ext(0x06, extra_val);
            if let Some(ref s) = cfg.sks {
                tr.sks_stretch(s.sc2_gkr_t, 1);
            }
            let ge = tr.challenge_ext::<G>();
            (ge, claimed_v + ge * extra_val)
        } else {
            (G::ZERO, claimed_v)
        };
        if let Some(ref s) = cfg.sks {
            tr.sks_stretch(s.batch_t, 1);
        }
        let gamma_mix = tr.challenge_ext::<P>();
        let mut gmix_pows = Vec::with_capacity(G::DEG);
        let mut cur_gp = P::ONE;
        for _ in 0..G::DEG {
            gmix_pows.push(cur_gp);
            cur_gp *= gamma_mix;
        }
        constraints.push(RecordedConstraint {
            start_var: 0,
            coeff: P::ONE,
            kind: ConstraintKind::MixedFullPoint {
                pt_g: z.to_vec(),
                gmix_pows: gmix_pows.clone(),
            },
        });
        if extra_val_opt.is_some() {
            let mut ub = Vec::with_capacity(G::DEG);
            for b in 0..G::DEG {
                let mut c = [Fp::ZERO; 7];
                c[b] = Fp::ONE;
                let eb = G::from_coeffs(&c[..G::DEG]);
                ub.push(lift_and_mix(gamma_extra * eb, &gmix_pows));
            }
            if let Some((terms, _)) = extra_sparse {
                let terms_p: Vec<(usize, P)> = terms
                    .iter()
                    .map(|&(idx, c)| (idx, apply_lift_basis(c, &ub)))
                    .collect();
                constraints.push(RecordedConstraint {
                    start_var: 0,
                    coeff: P::ONE,
                    kind: ConstraintKind::SparseTerms(terms_p),
                });
            } else {
                fused_u_basis = Some(ub);
            }
        }
        lift_and_mix(combined_g, &gmix_pows)
    };

    let verify_sc = |rd: &mut ProofReader,
                     tr: &mut Transcript,
                     cur_sum: &mut P,
                     all_alphas: &mut Vec<P>,
                     k: u32,
                     fold_ts: Option<&[u64]>,
                     sc2_min_t: u64,
                     k_branches: u32,
                     v_hashes: &mut usize|
     -> Result<Vec<P>, &'static str> {
        let flat = rd.read_ext::<P>((k as usize) * 2)?;
        let mut alphas = Vec::with_capacity(k as usize);
        for (step, pair) in flat.chunks_exact(2).enumerate() {
            let g0 = pair[0];
            let g2 = pair[1];
            let g1 = *cur_sum - g0;
            tr.absorb_ext(0x10, g0);
            tr.absorb_ext(0x11, g2);
            if let Some(fts) = fold_ts {
                let t_step = fts[step].max(sc2_min_t);
                if t_step > 1 {
                    tr.sks_stretch(t_step, k_branches);
                    *v_hashes += t_step as usize;
                }
            }
            let alpha = tr.challenge_ext::<P>();
            *cur_sum = eval_deg2_from_012(g0, g1, g2, alpha);
            alphas.push(alpha);
            all_alphas.push(alpha);
        }
        Ok(alphas)
    };

    // Round 0 sumcheck
    let (dom0_base, cosets0) = cfg.round_domain(0, cur_vars);
    let (fts0, sc2_min0, kb0) = match &cfg.sks {
        Some(s) => (Some(s.fold_ts[0].as_slice()), s.sc2_pcs_t, s.k_branches[0]),
        None => (None, 1, 1),
    };
    let mut prev_alphas = verify_sc(
        &mut rd,
        tr,
        &mut cur_sum,
        &mut all_alphas,
        cfg.fold_ks[0],
        fts0,
        sc2_min0,
        kb0,
        &mut verifier_hashes,
    )?;
    let mut prev_root = *root0;
    let mut prev_dom_base = dom0_base;
    let mut prev_cosets = cosets0;
    let mut prev_k = cfg.fold_ks[0];
    let mut prev_is_base = true;
    cur_vars -= cfg.fold_ks[0];

    // Intermediate rounds `r = 1 .. num_rounds`
    for r in 1..num_rounds {
        let root_r_slice = rd.read_bytes(cfg.digest_bytes)?;
        let mut root_r = [0u8; 32];
        root_r[0..cfg.digest_bytes].copy_from_slice(root_r_slice);
        tr.absorb_bytes(0x20, &root_r[0..cfg.digest_bytes]);

        let mut ood_pts = Vec::with_capacity(cfg.ood_samples);
        for _ in 0..cfg.ood_samples {
            ood_pts.push(challenge_ood_ext::<P>(tr));
        }
        let ood_vals = rd.read_ext::<P>(cfg.ood_samples)?;
        for &v in &ood_vals {
            tr.absorb_ext(0x21, v);
        }

        let pow_nonce = rd.read_u64()?;
        if let Some(ref s) = cfg.sks {
            verifier_hashes += tr.sks_verify_pow(
                pow_nonce,
                s.query_t_effs[r - 1],
                s.k_branches[r - 1],
                s.query_p_pows[r - 1],
            )?;
        } else {
            tr.verify_pow(pow_nonce, cfg.pow_bits[r - 1])?;
            verifier_hashes += 1;
        }

        let prev_num_leaves = prev_cosets << (prev_dom_base - prev_k);
        let mut sorted_idx = tr.challenge_indices_mod(cfg.queries[r - 1], prev_num_leaves);
        sorted_idx.sort_unstable();
        sorted_idx.dedup();
        let n_uniq = sorted_idx.len();
        let coset_sz = 1usize << prev_k;
        let leaf_elem_cnt = n_uniq
            .checked_mul(coset_sz)
            .ok_or("whir: leaf element count overflow")?;

        let mut leaf_hashes = Vec::with_capacity(n_uniq);
        let mut shift_pts = Vec::with_capacity(n_uniq);
        let mut shift_vals = Vec::with_capacity(n_uniq);

        if prev_is_base {
            let flat_leaves = rd.read_fp(leaf_elem_cnt)?;
            let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
            for (i, &idx) in sorted_idx.iter().enumerate() {
                let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
                packed.clear();
                pack_fp_slice(slice, &mut packed);
                leaf_hashes.push(hash_leaf_hw(0x01, &packed));
                verifier_hashes += (packed.len() + 64) / 64;
                let as_ext: Vec<P> = slice.iter().map(|&x| P::from_fp(x)).collect();
                let (folded_val, y_pt) =
                    fold_bitrev_coset_ext_multi(&as_ext, idx, prev_dom_base, prev_cosets, &prev_alphas);
                shift_pts.push(P::from_fp(y_pt));
                shift_vals.push(folded_val);
            }
        } else {
            let flat_leaves = rd.read_ext::<P>(leaf_elem_cnt)?;
            let mut packed = Vec::with_capacity((coset_sz * P::DEG * 31 + 7) / 8);
            for (i, &idx) in sorted_idx.iter().enumerate() {
                let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
                packed.clear();
                pack_ext_slice(slice, &mut packed);
                leaf_hashes.push(hash_leaf_hw(0x02, &packed));
                verifier_hashes += (packed.len() + 64) / 64;
                let (folded_val, y_pt) =
                    fold_bitrev_coset_ext_multi(slice, idx, prev_dom_base, prev_cosets, &prev_alphas);
                shift_pts.push(P::from_fp(y_pt));
                shift_vals.push(folded_val);
            }
        }

        let sib_len = rd.read_u32()? as usize;
        let sib_bytes = rd.read_bytes(sib_len)?;
        verifier_hashes += verify_octopus_general(
            &prev_root,
            prev_num_leaves,
            cfg.digest_bytes,
            &sorted_idx,
            &leaf_hashes,
            sib_bytes,
        )?;

        for &val in &shift_vals {
            tr.absorb_ext(0x22, val);
        }

        let start_var = all_alphas.len();
        if let Some(ref s) = cfg.sks {
            if s.shift_ts[r] > 1 {
                tr.sks_stretch(s.shift_ts[r], s.k_branches[r]);
                verifier_hashes += s.shift_ts[r] as usize;
            }
            for (&pt, &val) in ood_pts.iter().zip(ood_vals.iter()) {
                let g_i = tr.challenge_ext::<P>();
                constraints.push(RecordedConstraint {
                    start_var,
                    coeff: g_i,
                    kind: ConstraintKind::UnivariatePow(pt),
                });
                cur_sum += g_i * val;
            }
            for (&pt, &val) in shift_pts.iter().zip(shift_vals.iter()) {
                let g_i = tr.challenge_ext::<P>();
                constraints.push(RecordedConstraint {
                    start_var,
                    coeff: g_i,
                    kind: ConstraintKind::UnivariatePow(pt),
                });
                cur_sum += g_i * val;
            }
        } else {
            let gamma = tr.challenge_ext::<P>();
            let mut g_pow = gamma;
            for (&pt, &val) in ood_pts.iter().zip(ood_vals.iter()) {
                constraints.push(RecordedConstraint {
                    start_var,
                    coeff: g_pow,
                    kind: ConstraintKind::UnivariatePow(pt),
                });
                cur_sum += g_pow * val;
                g_pow *= gamma;
            }
            for (&pt, &val) in shift_pts.iter().zip(shift_vals.iter()) {
                constraints.push(RecordedConstraint {
                    start_var,
                    coeff: g_pow,
                    kind: ConstraintKind::UnivariatePow(pt),
                });
                cur_sum += g_pow * val;
                g_pow *= gamma;
            }
        }

        let (dom_base_r, cosets_r) = cfg.round_domain(r, cur_vars);
        let (fts_r, sc2_min_r, kb_r) = match &cfg.sks {
            Some(s) => (Some(s.fold_ts[r].as_slice()), s.sc2_pcs_t, s.k_branches[r]),
            None => (None, 1, 1),
        };
        prev_alphas = verify_sc(
            &mut rd,
            tr,
            &mut cur_sum,
            &mut all_alphas,
            cfg.fold_ks[r],
            fts_r,
            sc2_min_r,
            kb_r,
            &mut verifier_hashes,
        )?;
        prev_root = root_r;
        prev_dom_base = dom_base_r;
        prev_cosets = cosets_r;
        prev_k = cfg.fold_ks[r];
        prev_is_base = false;
        cur_vars -= cfg.fold_ks[r];
    }

    // Read final small polynomial in the clear
    let final_len = 1usize << cur_vars;
    let final_coeffs = rd.read_ext::<P>(final_len)?;
    for &c in &final_coeffs {
        tr.absorb_ext(0x30, c);
    }

    // Final PoW / Nested `SKS-FS` + STIR check against last Merkle tree `prev_root`!
    let final_pow_nonce = rd.read_u64()?;
    if let Some(ref s) = cfg.sks {
        verifier_hashes += tr.sks_verify_pow(
            final_pow_nonce,
            s.query_t_effs[num_rounds - 1],
            s.k_branches[num_rounds - 1],
            s.query_p_pows[num_rounds - 1],
        )?;
    } else {
        tr.verify_pow(final_pow_nonce, cfg.pow_bits[num_rounds - 1])?;
        verifier_hashes += 1;
    }

    let prev_num_leaves = prev_cosets << (prev_dom_base - prev_k);
    let mut sorted_idx = tr.challenge_indices_mod(cfg.queries[num_rounds - 1], prev_num_leaves);
    sorted_idx.sort_unstable();
    sorted_idx.dedup();
    let n_uniq = sorted_idx.len();
    let coset_sz = 1usize << prev_k;
    let final_leaf_elem_cnt = n_uniq
        .checked_mul(coset_sz)
        .ok_or("whir: final leaf element count overflow")?;

    let mut leaf_hashes = Vec::with_capacity(n_uniq);
    if prev_is_base {
        let flat_leaves = rd.read_fp(final_leaf_elem_cnt)?;
        let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
        for (i, &idx) in sorted_idx.iter().enumerate() {
            let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
            packed.clear();
            pack_fp_slice(slice, &mut packed);
            leaf_hashes.push(hash_leaf_hw(0x01, &packed));
            verifier_hashes += (packed.len() + 64) / 64;
            let as_ext: Vec<P> = slice.iter().map(|&x| P::from_fp(x)).collect();
            let (folded_val, y_pt) =
                fold_bitrev_coset_ext_multi(&as_ext, idx, prev_dom_base, prev_cosets, &prev_alphas);
            let expected_val = eval_univariate_ext(&final_coeffs, P::from_fp(y_pt));
            if folded_val != expected_val {
                return Err("whir: final STIR evaluation mismatch");
            }
        }
    } else {
        let flat_leaves = rd.read_ext::<P>(final_leaf_elem_cnt)?;
        let mut packed = Vec::with_capacity((coset_sz * P::DEG * 31 + 7) / 8);
        for (i, &idx) in sorted_idx.iter().enumerate() {
            let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
            packed.clear();
            pack_ext_slice(slice, &mut packed);
            leaf_hashes.push(hash_leaf_hw(0x02, &packed));
            verifier_hashes += (packed.len() + 64) / 64;
            let (folded_val, y_pt) =
                fold_bitrev_coset_ext_multi(slice, idx, prev_dom_base, prev_cosets, &prev_alphas);
            let expected_val = eval_univariate_ext(&final_coeffs, P::from_fp(y_pt));
            if folded_val != expected_val {
                return Err("whir: final STIR evaluation mismatch");
            }
        }
    }

    let sib_len = rd.read_u32()? as usize;
    let sib_bytes = rd.read_bytes(sib_len)?;
    verifier_hashes += verify_octopus_general(
        &prev_root,
        prev_num_leaves,
        cfg.digest_bytes,
        &sorted_idx,
        &leaf_hashes,
        sib_bytes,
    )?;

    rd.ensure_eof()?;

    // Final Exact Sumcheck Consistency Check (ZERO extra sumcheck bytes!):
    let folded_vars = all_alphas.len();
    if folded_vars + (cur_vars as usize) != cfg.num_vars as usize {
        return Err("whir: folded variable count mismatch");
    }

    let mut expected_sum = P::ZERO;
    for con in &constraints {
        match &con.kind {
            ConstraintKind::FullPoint(pt) => {
                let mut prefix = con.coeff;
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    prefix *= (P::ONE - a) + a * pt[i];
                }
                let tail_eval = eval_multilinear_ext(&final_coeffs, &pt[folded_vars..]);
                expected_sum += prefix * tail_eval;
            }
            ConstraintKind::MixedFullPoint { pt_g, gmix_pows } => {
                // Exact `O(m)` tensor-algebra evaluation in `P[X] / (f_G(X))`:
                let deg = G::DEG;
                let mut prefix_a = vec![P::ZERO; deg];
                prefix_a[0] = P::ONE;
                let mut fac = vec![P::ZERO; deg];
                let mut next_a = vec![P::ZERO; deg];
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    let one_m_a = P::ONE - a;
                    let c = pt_g[i].coeffs();
                    fac[0] = one_m_a + a.scale_fp(c[0]);
                    for d in 1..deg {
                        fac[d] = a.scale_fp(c[d]);
                    }
                    G::mul_tensor_poly(&prefix_a, &fac, &mut next_a);
                    prefix_a.copy_from_slice(&next_a);
                }
                let tail_w_g = build_pow_eq_table(&pt_g[folded_vars..]);
                let mut tail_a = vec![P::ZERO; deg];
                for (hi, &fc) in final_coeffs.iter().enumerate() {
                    let tc = tail_w_g[hi].coeffs();
                    for d in 0..deg {
                        tail_a[d] += fc.scale_fp(tc[d]);
                    }
                }
                let mut prod_a = vec![P::ZERO; deg];
                G::mul_tensor_poly(&prefix_a, &tail_a, &mut prod_a);
                let mut contrib = P::ZERO;
                for d in 0..deg {
                    contrib += gmix_pows[d] * prod_a[d];
                }
                expected_sum += con.coeff * contrib;
            }
            ConstraintKind::UnivariatePow(y) => {
                let mut prefix = con.coeff;
                let mut y_pow = *y;
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    prefix *= (P::ONE - a) + a * y_pow;
                    y_pow = y_pow.sq();
                }
                let tail_eval = eval_univariate_ext(&final_coeffs, y_pow);
                expected_sum += prefix * tail_eval;
            }
            ConstraintKind::SparseTerms(terms) => {
                let lo_mask = (1usize << folded_vars) - 1;
                let mut acc = P::ZERO;
                for &(idx, c) in terms {
                    let lo = idx & lo_mask;
                    let hi = idx >> folded_vars;
                    if hi >= final_coeffs.len() {
                        return Err("whir: sparse constraint index out of bounds");
                    }
                    let mut eq_lo = P::ONE;
                    for b in 0..folded_vars {
                        let a = all_alphas[b];
                        if ((lo >> b) & 1) == 1 {
                            eq_lo *= a;
                        } else {
                            eq_lo *= P::ONE - a;
                        }
                    }
                    acc += c * eq_lo * final_coeffs[hi];
                }
                expected_sum += con.coeff * acc;
            }
        }
    }

    if let (Some((_, eval_fn)), Some(ref ub)) = (extra_fused.take(), &fused_u_basis) {
        expected_sum += eval_fn(&all_alphas, &final_coeffs, ub);
    }

    if expected_sum != cur_sum {
        return Err("whir: final sumcheck inner-product mismatch!");
    }

    Ok(verifier_hashes)
}

/// Convenience wrapper for single-field `Fp5` chained WHIR proving.
pub fn whir_prove_chained(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[Fp5],
    claimed_v: Fp5,
    extra_sparse: Option<(&[(usize, Fp5)], Fp5)>,
) -> (Vec<u8>, WhirBenchResult) {
    whir_prove_chained_mixed::<Fp5, Fp5>(cfg, tr, coeffs0, tree0, z, claimed_v, extra_sparse)
}

/// Convenience wrapper for single-field `Fp5` chained WHIR verification.
pub fn whir_verify_chained(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    root0: &[u8; 32],
    z: &[Fp5],
    claimed_v: Fp5,
    extra_sparse: Option<(&[(usize, Fp5)], Fp5)>,
    proof_bytes: &[u8],
) -> Result<usize, &'static str> {
    whir_verify_chained_mixed::<Fp5, Fp5>(cfg, tr, root0, z, claimed_v, extra_sparse, proof_bytes)
}

/// Standalone WHIR PCS prove wrapper (creates a domain-separated transcript bound to `journal`).
pub fn whir_prove(
    cfg: &WhirConfig,
    journal: &[u8],
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[Fp5],
    claimed_v: Fp5,
) -> (Vec<u8>, WhirBenchResult) {
    let mut tr = Transcript::new(b"bip32-pq-zkp:whir-pcs-fp5:v2");
    tr.absorb_bytes(0x01, journal);
    whir_prove_chained(cfg, &mut tr, coeffs0, tree0, z, claimed_v, None)
}

/// Standalone WHIR PCS verify wrapper matching `whir_prove`.
pub fn whir_verify(
    cfg: &WhirConfig,
    journal: &[u8],
    root0: &[u8; 32],
    z: &[Fp5],
    claimed_v: Fp5,
    proof_bytes: &[u8],
) -> Result<usize, &'static str> {
    let mut tr = Transcript::new(b"bip32-pq-zkp:whir-pcs-fp5:v2");
    tr.absorb_bytes(0x01, journal);
    whir_verify_chained(cfg, &mut tr, root0, z, claimed_v, None, proof_bytes)
}

/// Run real end-to-end WHIR PCS commit + prove + independent verify + 6/6 tamper rejection tests
/// across a list of optimizer-selected `WhirConfig`s.
pub fn run_real_whir_configs(
    journal_72: &[u8; 72],
    witness_fp: &[Fp],
    configs: &[WhirConfig],
) -> Vec<WhirBenchResult> {
    let mut results = Vec::with_capacity(configs.len());

    let mut z_tr = Transcript::new(b"bip32-pq-zkp:whir-bench-point:v2");
    z_tr.absorb_bytes(0x01, journal_72);

    for (cfg_idx, cfg) in configs.iter().enumerate() {
        let n = 1usize << cfg.num_vars;
        assert!(witness_fp.len() <= n, "witness exceeds 2^num_vars");
        let mut coeffs = vec![Fp::ZERO; n];
        coeffs[..witness_fp.len()].copy_from_slice(witness_fp);

        let z: Vec<Fp5> = (0..cfg.num_vars).map(|_| z_tr.challenge_fp5()).collect();
        let claimed_v = eval_multilinear_fp(&coeffs, &z);

        let t_commit = Instant::now();
        let (tree0, root0) = whir_commit(cfg, &coeffs);
        let commit_ms = t_commit.elapsed().as_secs_f64() * 1000.0;

        let (proof, mut res) = whir_prove(cfg, journal_72, &coeffs, &tree0, &z, claimed_v);
        res.commit_ms = commit_ms;

        let t_verify = Instant::now();
        let v_hashes = whir_verify(cfg, journal_72, &root0, &z, claimed_v, &proof)
            .expect("honest standalone WHIR proof MUST verify!");
        res.verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;
        res.verifier_hashes = v_hashes;

        if cfg_idx == 0 {
            let bad_v = claimed_v + Fp5::ONE;
            assert!(whir_verify(cfg, journal_72, &root0, &z, bad_v, &proof).is_err());
            let mut bad_j = *journal_72;
            bad_j[10] ^= 0x01;
            assert!(whir_verify(cfg, &bad_j, &root0, &z, claimed_v, &proof).is_err());
            let mut p_sc = proof.clone();
            p_sc[4] ^= 0x01;
            assert!(whir_verify(cfg, journal_72, &root0, &z, claimed_v, &p_sc).is_err());
            let mut p_mid = proof.clone();
            let mid = p_mid.len() / 2;
            p_mid[mid] ^= 0x80;
            assert!(whir_verify(cfg, journal_72, &root0, &z, claimed_v, &p_mid).is_err());
            let mut p_sib = proof.clone();
            let tail = p_sib.len() - 4;
            p_sib[tail] ^= 0x01;
            assert!(whir_verify(cfg, journal_72, &root0, &z, claimed_v, &p_sib).is_err());
            let mut p_trail = proof.clone();
            p_trail.push(0x00);
            assert!(whir_verify(cfg, journal_72, &root0, &z, claimed_v, &p_trail).is_err());
        }

        results.push(res);
    }
    results
}
