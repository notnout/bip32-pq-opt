//! Real End-to-End WHIR Multilinear Polynomial Commitment Scheme (`ePrint 2024/1586`):
//! - KoalaBear `F_p` (`p = 2^31 - 2^24 + 1`) + irreducible `F_{p^4} = F_p[X]/(X^4 - 3)`
//! - Parallel 18-core DIF Bit-Reversed Radix-2 NTT (zero bit-reversal shuffle!)
//! - 18-core ARMv8 `FEAT_SHA256` Octopus Merged Merkle Trees + PoW Grinding
//! - Degree-2 compressed sumcheck `(g(0), g(2))` + tight 31-bit/124-bit field packing
//! - Complete binary serialization -> independent byte-level verifier -> 6 adversarial forgery tests!

use crate::koala::{
    build_twiddles_mont, eval_bitrev_coset_fp, eval_bitrev_coset_fp4, fold_bitrev_coset,
    ntt_dif_fp4_bitrev, ntt_dif_fp4_coset_into, ntt_dif_fp_bitrev, ntt_dif_fp_coset_into,
    pack_fp4_slice, pack_fp_slice, unpack_fp4_slice, unpack_fp_slice, Fp, Fp4,
};
use crate::octopus_merkle::{hash_leaf_hw, verify_octopus, OctopusMerkleTree};
use crate::rng::zeroize_fp4;
use crate::transcript::Transcript;
use std::thread;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct WhirConfig {
    pub name: &'static str,
    pub num_vars: u32,
    pub digest_bytes: usize,
    pub ood_samples: usize,
    /// Folding schedule `[k_0, k_1, ..., k_{R-1}]` (total folded vars = sum(k), remaining = final poly vars).
    pub fold_ks: Vec<u32>,
    /// Log2 inverse rate for each committed Merkle tree `[r_0, r_1, ..., r_{R-1}]` (len == fold_ks.len()).
    pub inv_rate_log2s: Vec<u32>,
    /// STIR shift queries into each committed Merkle tree `[q_0, q_1, ..., q_{R-1}]` (len == fold_ks.len()).
    pub queries: Vec<usize>,
    /// PoW grinding bits per query round `[pow_0, ..., pow_{R-1}]` (len == fold_ks.len()).
    pub pow_bits: Vec<u32>,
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
// Multilinear & Univariate Evaluation Helpers
// ============================================================================

/// Build table `w[b] = prod_{i=0..m-1} z[i]^{b_i}` of length `2^m`.
fn build_pow_eq_table(z: &[Fp4]) -> Vec<Fp4> {
    let m = z.len();
    let mut w = Vec::with_capacity(1usize << m);
    w.push(Fp4::ONE);
    for &zi in z {
        let cur_len = w.len();
        for idx in 0..cur_len {
            let v = w[idx] * zi;
            w.push(v);
        }
    }
    w
}

/// Add `scale * pow_eq_table(pow_vec(y, m))` into `w` in-place (parallelized for large `m`).
fn add_univariate_weight(w: &mut [Fp4], y: Fp4, scale: Fp4) {
    let m = w.len().trailing_zeros() as usize;
    let mut pows = Vec::with_capacity(m);
    let mut cur = y;
    for _ in 0..m {
        pows.push(cur);
        cur = cur.sq();
    }
    // Build table starting from `scale`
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
pub fn eval_multilinear_fp(coeffs: &[Fp], z: &[Fp4]) -> Fp4 {
    let w = build_pow_eq_table(z);
    let mut acc = Fp4::ZERO;
    for (&c, &wi) in coeffs.iter().zip(w.iter()) {
        acc += wi.scale_fp(c);
    }
    acc
}

pub fn eval_multilinear_fp4(coeffs: &[Fp4], z: &[Fp4]) -> Fp4 {
    let w = build_pow_eq_table(z);
    let mut acc = Fp4::ZERO;
    for (&c, &wi) in coeffs.iter().zip(w.iter()) {
        acc += c * wi;
    }
    acc
}

/// Evaluate univariate polynomial `hat_f(y) = sum_b coeffs[b] * y^b` via Horner's rule.
fn eval_univariate_fp4(coeffs: &[Fp4], y: Fp4) -> Fp4 {
    let mut acc = Fp4::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc * y + c;
    }
    acc
}

/// Exact Lagrange evaluation of degree-2 polynomial `g` at `alpha` from `(g(0), g(1), g(2))`.
#[inline]
fn eval_deg2_from_012(g0: Fp4, g1: Fp4, g2: Fp4, alpha: Fp4) -> Fp4 {
    let one = Fp4::ONE;
    let two = Fp4::from_fp(Fp::TWO);
    let inv2 = Fp::INV_TWO;
    let a_m1 = alpha - one;
    let a_m2 = alpha - two;
    let l0 = (a_m1 * a_m2).scale_fp(inv2);
    let l1 = -(alpha * a_m2);
    let l2 = (alpha * a_m1).scale_fp(inv2);
    g0 * l0 + g1 * l1 + g2 * l2
}

/// Run `k` sumcheck rounds on `(coeffs, weight)`, folding LSB variable each round (18-core parallel for large `half`).
fn run_sumcheck_rounds(
    coeffs: &mut Vec<Fp4>,
    weight: &mut Vec<Fp4>,
    cur_sum: &mut Fp4,
    k: u32,
    transcript: &mut Transcript,
    sc_polys: &mut Vec<(Fp4, Fp4)>,
) -> Vec<Fp4> {
    let mut alphas = Vec::with_capacity(k as usize);
    let nt = thread::available_parallelism().map(|n| n.get()).unwrap_or(8).min(18);
    for _ in 0..k {
        let half = coeffs.len() / 2;
        let (g0, g1, g2) = if half < 4096 {
            let (mut g0, mut g1, mut g2) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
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
                            let (mut g0, mut g1, mut g2) = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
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
                let mut tot = (Fp4::ZERO, Fp4::ZERO, Fp4::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1; tot.2 += x.2;
                }
                tot
            })
        };
        debug_assert_eq!(g0 + g1, *cur_sum, "sumcheck round invariant broken!");

        sc_polys.push((g0, g2));
        transcript.absorb_fp4(0x10, g0);
        transcript.absorb_fp4(0x11, g2);
        let alpha = transcript.challenge_fp4();
        alphas.push(alpha);

        *cur_sum = eval_deg2_from_012(g0, g1, g2, alpha);

        let one_minus_a = Fp4::ONE - alpha;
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
            let mut next_c = vec![Fp4::ZERO; half];
            let mut next_w = vec![Fp4::ZERO; half];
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

/// Streaming Multi-Coset Base-Field (`Fp`) WHIR Commitment:
/// evaluates and hashes one `<= 2^24` coset (`64 MB`) at a time instead of materializing
/// a full `2^27` (`537 MB`) codeword buffer, dropping the NTT buffer before Merkle construction!
fn commit_fp_multicoset_streaming(
    coeffs: &[Fp],
    domain_log2: u32,
    fold_k: u32,
    digest_bytes: usize,
) -> OctopusMerkleTree {
    let coset_sz = 1usize << fold_k;
    let total_leaves = 1usize << (domain_log2 - fold_k);
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    let (sub_log2, num_cosets) = if domain_log2 <= 24 {
        (domain_log2, 1usize)
    } else {
        let cb = domain_log2 - 24;
        assert!(cb <= 6, "max 64 disjoint cosets in KoalaBear");
        (24u32, 1usize << cb)
    };
    let sub_len = 1usize << sub_log2;
    let leaves_per_coset = sub_len / coset_sz;
    let tw_mont = build_twiddles_mont(sub_log2);
    let mut buf = vec![Fp::ZERO; sub_len];
    let mut leaf_hashes = vec![[0u8; 32]; total_leaves];

    for c in 0..num_cosets {
        ntt_dif_fp_coset_into(coeffs, c, &mut buf, &tw_mont);
        let h_slice = &mut leaf_hashes[c * leaves_per_coset..(c + 1) * leaves_per_coset];
        let chunk_sz = (leaves_per_coset + n_threads - 1) / n_threads;
        let buf_ref = &buf;
        thread::scope(|s| {
            for (t_idx, h_chunk) in h_slice.chunks_mut(chunk_sz).enumerate() {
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
    drop(buf);
    drop(tw_mont);
    OctopusMerkleTree::from_leaf_hashes(leaf_hashes, digest_bytes)
}

/// Streaming Multi-Coset Extension-Field (`Fp4`) WHIR Commitment:
/// evaluates and hashes one `<= 2^24` coset (`256 MB`) at a time instead of materializing
/// a full `2^26` (`1.07 GB`) `Fp4` codeword buffer!
fn commit_fp4_multicoset_streaming(
    coeffs: &[Fp4],
    domain_log2: u32,
    fold_k: u32,
    digest_bytes: usize,
) -> OctopusMerkleTree {
    let coset_sz = 1usize << fold_k;
    let total_leaves = 1usize << (domain_log2 - fold_k);
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    let (sub_log2, num_cosets) = if domain_log2 <= 24 {
        (domain_log2, 1usize)
    } else {
        let cb = domain_log2 - 24;
        assert!(cb <= 6, "max 64 disjoint cosets in KoalaBear");
        (24u32, 1usize << cb)
    };
    let sub_len = 1usize << sub_log2;
    let leaves_per_coset = sub_len / coset_sz;
    let tw_mont = build_twiddles_mont(sub_log2);
    let mut buf = vec![Fp4::ZERO; sub_len];
    let mut leaf_hashes = vec![[0u8; 32]; total_leaves];

    for c in 0..num_cosets {
        ntt_dif_fp4_coset_into(coeffs, c, &mut buf, &tw_mont);
        let h_slice = &mut leaf_hashes[c * leaves_per_coset..(c + 1) * leaves_per_coset];
        let chunk_sz = (leaves_per_coset + n_threads - 1) / n_threads;
        let buf_ref = &buf;
        thread::scope(|s| {
            for (t_idx, h_chunk) in h_slice.chunks_mut(chunk_sz).enumerate() {
                let start = t_idx * chunk_sz;
                s.spawn(move || {
                    let mut packed = Vec::with_capacity((coset_sz * 4 * 31 + 7) / 8);
                    for (off, dst) in h_chunk.iter_mut().enumerate() {
                        let local_i = start + off;
                        packed.clear();
                        pack_fp4_slice(
                            &buf_ref[local_i * coset_sz..(local_i + 1) * coset_sz],
                            &mut packed,
                        );
                        *dst = hash_leaf_hw(0x02, &packed);
                    }
                });
            }
        });
    }
    drop(buf);
    drop(tw_mont);
    OctopusMerkleTree::from_leaf_hashes(leaf_hashes, digest_bytes)
}

/// Parallel on-demand evaluation of ONLY the `<= 30` queried Round-0 `Fp` cosets directly from `coeffs`.
fn eval_queried_cosets_fp(
    coeffs: &[Fp],
    sorted_idx: &[usize],
    domain_log2: u32,
    fold_k: u32,
) -> Vec<Vec<Fp>> {
    if sorted_idx.len() <= 2 || coeffs.len() < 32768 {
        return sorted_idx
            .iter()
            .map(|&idx| eval_bitrev_coset_fp(coeffs, idx, domain_log2, fold_k))
            .collect();
    }
    let mut out = vec![Vec::new(); sorted_idx.len()];
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8).min(sorted_idx.len());
    let chunk = (sorted_idx.len() + n_threads - 1) / n_threads;
    thread::scope(|s| {
        for (idx_ch, out_ch) in sorted_idx.chunks(chunk).zip(out.chunks_mut(chunk)) {
            s.spawn(move || {
                for (&idx, dst) in idx_ch.iter().zip(out_ch.iter_mut()) {
                    *dst = eval_bitrev_coset_fp(coeffs, idx, domain_log2, fold_k);
                }
            });
        }
    });
    out
}

/// On-demand evaluation of ONLY the `<= 19` queried Round 1+ `Fp4` cosets directly from `coeffs`.
fn eval_queried_cosets_fp4(
    coeffs: &[Fp4],
    sorted_idx: &[usize],
    domain_log2: u32,
    fold_k: u32,
) -> Vec<Vec<Fp4>> {
    if sorted_idx.len() <= 2 || coeffs.len() < 4096 {
        return sorted_idx
            .iter()
            .map(|&idx| eval_bitrev_coset_fp4(coeffs, idx, domain_log2, fold_k))
            .collect();
    }
    let mut out = vec![Vec::new(); sorted_idx.len()];
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8).min(sorted_idx.len());
    let chunk = (sorted_idx.len() + n_threads - 1) / n_threads;
    thread::scope(|s| {
        for (idx_ch, out_ch) in sorted_idx.chunks(chunk).zip(out.chunks_mut(chunk)) {
            s.spawn(move || {
                for (&idx, dst) in idx_ch.iter().zip(out_ch.iter_mut()) {
                    *dst = eval_bitrev_coset_fp4(coeffs, idx, domain_log2, fold_k);
                }
            });
        }
    });
    out
}

/// Parallel 18-core leaf hashing + Octopus Merkle tree construction for base-field (`Fp`) cosets.
fn commit_fp_codeword(
    evals_br: &[Fp],
    fold_k: u32,
    digest_bytes: usize,
) -> OctopusMerkleTree {
    let coset_sz = 1usize << fold_k;
    let num_leaves = evals_br.len() / coset_sz;
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    let mut leaf_hashes = vec![[0u8; 32]; num_leaves];
    let chunk_sz = (num_leaves + n_threads - 1) / n_threads;

    thread::scope(|s| {
        for (t_idx, h_chunk) in leaf_hashes.chunks_mut(chunk_sz).enumerate() {
            let start = t_idx * chunk_sz;
            s.spawn(move || {
                let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
                for (off, dst) in h_chunk.iter_mut().enumerate() {
                    let leaf_i = start + off;
                    packed.clear();
                    pack_fp_slice(&evals_br[leaf_i * coset_sz..(leaf_i + 1) * coset_sz], &mut packed);
                    *dst = hash_leaf_hw(0x01, &packed);
                }
            });
        }
    });

    OctopusMerkleTree::from_leaf_hashes(leaf_hashes, digest_bytes)
}

/// Parallel 18-core leaf hashing + Octopus Merkle tree construction for extension-field (`Fp4`) cosets.
fn commit_fp4_codeword(
    evals_br: &[Fp4],
    fold_k: u32,
    digest_bytes: usize,
) -> OctopusMerkleTree {
    let coset_sz = 1usize << fold_k;
    let num_leaves = evals_br.len() / coset_sz;
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    let mut leaf_hashes = vec![[0u8; 32]; num_leaves];
    let chunk_sz = (num_leaves + n_threads - 1) / n_threads;

    thread::scope(|s| {
        for (t_idx, h_chunk) in leaf_hashes.chunks_mut(chunk_sz).enumerate() {
            let start = t_idx * chunk_sz;
            s.spawn(move || {
                let mut packed = Vec::with_capacity((coset_sz * 4 * 31 + 7) / 8);
                for (off, dst) in h_chunk.iter_mut().enumerate() {
                    let leaf_i = start + off;
                    packed.clear();
                    pack_fp4_slice(&evals_br[leaf_i * coset_sz..(leaf_i + 1) * coset_sz], &mut packed);
                    *dst = hash_leaf_hw(0x02, &packed);
                }
            });
        }
    });

    OctopusMerkleTree::from_leaf_hashes(leaf_hashes, digest_bytes)
}

// ============================================================================
// Binary Proof Format & Exact Serialization / Deserialization
// ============================================================================

struct ProofWriter {
    buf: Vec<u8>,
}

impl ProofWriter {
    fn new() -> Self { Self { buf: Vec::with_capacity(48 * 1024) } }
    fn push_u32(&mut self, v: u32) { self.buf.extend_from_slice(&v.to_le_bytes()); }
    fn push_u64(&mut self, v: u64) { self.buf.extend_from_slice(&v.to_le_bytes()); }
    fn push_bytes(&mut self, b: &[u8]) { self.buf.extend_from_slice(b); }
    fn push_fp(&mut self, elems: &[Fp]) { pack_fp_slice(elems, &mut self.buf); }
    fn push_fp4(&mut self, elems: &[Fp4]) { pack_fp4_slice(elems, &mut self.buf); }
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
    fn read_fp4(&mut self, count: usize) -> Result<Vec<Fp4>, &'static str> {
        let (v, used) = unpack_fp4_slice(&self.buf[self.pos..], count).ok_or("bad packed fp4")?;
        self.pos += used;
        Ok(v)
    }
    fn ensure_eof(&self) -> Result<(), &'static str> {
        if self.pos != self.buf.len() { Err("trailing proof bytes") } else { Ok(()) }
    }
}

// ============================================================================
// REAL WHIR PROVER & INDEPENDENT VERIFIER
// ============================================================================

/// Commit to a base-field multilinear witness polynomial `coeffs` (`len = 2^cfg.num_vars`)
/// using **streaming multi-coset evaluation** (`64 MB` peak NTT buffer instead of `537 MB`!).
pub fn whir_commit(
    cfg: &WhirConfig,
    coeffs: &[Fp],
) -> (OctopusMerkleTree, [u8; 32]) {
    assert_eq!(coeffs.len(), 1usize << cfg.num_vars);
    let domain_log2 = cfg.num_vars + cfg.inv_rate_log2s[0];
    let tree0 = commit_fp_multicoset_streaming(coeffs, domain_log2, cfg.fold_ks[0], cfg.digest_bytes);
    let root0 = tree0.root();
    (tree0, root0)
}

/// Absorb complete `WhirConfig` parameters into the Fiat-Shamir transcript so no schedule
/// parameter (`num_vars`, `digest_bytes`, `ood_samples`, `fold_ks`, rates, queries, PoW) can float unbound!
fn absorb_whir_config(tr: &mut Transcript, cfg: &WhirConfig) {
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
}

/// Sample a uniform OOD evaluation point `z ∈ F_{p^4} \ F_p` (strictly disjoint from evaluation domain `L ⊂ F_p`!).
#[inline]
fn challenge_ood_fp4(tr: &mut Transcript) -> Fp4 {
    loop {
        let z = tr.challenge_fp4();
        if z.0[1] != Fp::ZERO || z.0[2] != Fp::ZERO || z.0[3] != Fp::ZERO {
            return z;
        }
    }
}

/// Generate a REAL serialized WHIR proof (`Vec<u8>`) proving `f(z) == claimed_v` bound to `journal`.
pub fn whir_prove(
    cfg: &WhirConfig,
    journal: &[u8],
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[Fp4],
    claimed_v: Fp4,
) -> (Vec<u8>, WhirBenchResult) {
    let mut tr = Transcript::new(b"bip32-pq-zkp:whir-pcs:v2");
    tr.absorb_bytes(0x01, journal);
    whir_prove_chained(cfg, &mut tr, coeffs0, tree0, z, claimed_v, None)
}

/// Chained-transcript WHIR Prover supporting streaming zero-bloat commitments AND an optional
/// batched sparse linear claim `extra_sparse = Some((terms, claimed_val))` (used to verify
/// CFS17 Sumcheck-3 ZK mask openings inside the exact same WHIR proof!).
pub fn whir_prove_chained(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    coeffs0: &[Fp],
    tree0: &OctopusMerkleTree,
    z: &[Fp4],
    claimed_v: Fp4,
    extra_sparse: Option<(&[(usize, Fp4)], Fp4)>,
) -> (Vec<u8>, WhirBenchResult) {
    let t_prove = Instant::now();
    let num_rounds = cfg.fold_ks.len();
    assert!(num_rounds >= 1);
    assert_eq!(cfg.inv_rate_log2s.len(), num_rounds);
    assert_eq!(cfg.queries.len(), num_rounds);
    assert_eq!(cfg.pow_bits.len(), num_rounds);

    absorb_whir_config(tr, cfg);
    let root0 = tree0.root();
    tr.absorb_bytes(0x02, &root0[0..cfg.digest_bytes]);
    for &zi in z {
        tr.absorb_fp4(0x03, zi);
    }
    tr.absorb_fp4(0x04, claimed_v);

    let mut w_out = ProofWriter::new();
    let mut merkle_bytes_total = 0usize;
    let mut leaf_bytes_total = 0usize;
    let mut sumcheck_ood_bytes_total = 0usize;
    let mut unique_queries_per_round = Vec::with_capacity(num_rounds);
    let mut siblings_per_round = Vec::with_capacity(num_rounds);

    let mut cur_coeffs: Vec<Fp4> = coeffs0.iter().map(|&c| Fp4::from_fp(c)).collect();
    let mut cur_weight = build_pow_eq_table(z);
    let mut cur_sum = claimed_v;
    if let Some((terms, extra_val)) = extra_sparse {
        tr.absorb_fp4(0x06, extra_val);
        let gamma_extra = tr.challenge_fp4();
        for &(idx, coeff) in terms {
            cur_weight[idx] += gamma_extra * coeff;
        }
        cur_sum += gamma_extra * extra_val;
    }
    let mut cur_vars = cfg.num_vars;

    // Track previous round's compact polynomial coefficients + Merkle tree for STIR opening
    // (holds ONLY `coeffs` = 4 MB / 256 KB / 16 KB instead of `537 MB` / `1.07 GB` codewords!)
    enum PrevCodeword<'a> {
        BaseFp(&'a [Fp], &'a OctopusMerkleTree, u32, u32), // (coeffs, tree, domain_log2, fold_k)
        ExtFp4(Vec<Fp4>, OctopusMerkleTree, u32, u32),
    }
    let mut prev_cw = PrevCodeword::BaseFp(
        coeffs0,
        tree0,
        cfg.num_vars + cfg.inv_rate_log2s[0],
        cfg.fold_ks[0],
    );

    // Round 0 initial sumcheck (folds first `k_0` variables)
    let mut prev_alphas = {
        let mut sc_polys = Vec::with_capacity(cfg.fold_ks[0] as usize);
        let alphas = run_sumcheck_rounds(
            &mut cur_coeffs,
            &mut cur_weight,
            &mut cur_sum,
            cfg.fold_ks[0],
            tr,
            &mut sc_polys,
        );
        let flat: Vec<Fp4> = sc_polys.iter().flat_map(|&(a, b)| [a, b]).collect();
        let before = w_out.buf.len();
        w_out.push_fp4(&flat);
        sumcheck_ood_bytes_total += w_out.buf.len() - before;
        cur_vars -= cfg.fold_ks[0];
        alphas
    };

    // Intermediate folding rounds `r = 1 .. num_rounds` (streaming commit to folded codeword, opens `prev_cw`!)
    for r in 1..num_rounds {
        let domain_log2_r = cur_vars + cfg.inv_rate_log2s[r];
        let coeffs_r_saved = cur_coeffs.clone();
        let tree_r = commit_fp4_multicoset_streaming(&cur_coeffs, domain_log2_r, cfg.fold_ks[r], cfg.digest_bytes);
        let root_r = tree_r.root();

        // Commit root_r
        let before_meta = w_out.buf.len();
        w_out.push_bytes(&root_r[0..cfg.digest_bytes]);
        tr.absorb_bytes(0x20, &root_r[0..cfg.digest_bytes]);

        // OOD samples on current folded polynomial `cur_coeffs` (strictly outside domain `L ⊂ F_p`!)
        let mut ood_pts = Vec::with_capacity(cfg.ood_samples);
        let mut ood_vals = Vec::with_capacity(cfg.ood_samples);
        for _ in 0..cfg.ood_samples {
            let z_ood = challenge_ood_fp4(tr);
            let v_ood = eval_univariate_fp4(&cur_coeffs, z_ood);
            ood_pts.push(z_ood);
            ood_vals.push(v_ood);
        }
        w_out.push_fp4(&ood_vals);
        for &v in &ood_vals {
            tr.absorb_fp4(0x21, v);
        }

        // PoW Grinding + STIR Shift Queries into `prev_cw` (round r - 1)
        let pow_nonce = tr.grind_pow(cfg.pow_bits[r - 1]);
        w_out.push_u64(pow_nonce);
        sumcheck_ood_bytes_total += w_out.buf.len() - before_meta;

        let (shift_pts, shift_vals) = match &prev_cw {
            PrevCodeword::BaseFp(coeffs_p, tree_p, dom_p, k_p) => {
                let raw_idx = tr.challenge_indices(cfg.queries[r - 1], tree_p.height);
                let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
                unique_queries_per_round.push(sorted_idx.len());
                siblings_per_round.push(n_sib);

                let coset_sz = 1usize << *k_p;
                let queried_leaves = eval_queried_cosets_fp(coeffs_p, &sorted_idx, *dom_p, *k_p);
                let before_l = w_out.buf.len();
                let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
                let mut s_pts = Vec::with_capacity(sorted_idx.len());
                let mut s_vals = Vec::with_capacity(sorted_idx.len());
                for (&idx, slice) in sorted_idx.iter().zip(queried_leaves.iter()) {
                    all_leaf_elems.extend_from_slice(slice);
                    let as_fp4: Vec<Fp4> = slice.iter().map(|&x| Fp4::from_fp(x)).collect();
                    let (folded_val, y_pt) = fold_bitrev_coset(&as_fp4, idx, *dom_p, &prev_alphas);
                    s_pts.push(Fp4::from_fp(y_pt));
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
            PrevCodeword::ExtFp4(coeffs_p, tree_p, dom_p, k_p) => {
                let raw_idx = tr.challenge_indices(cfg.queries[r - 1], tree_p.height);
                let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
                unique_queries_per_round.push(sorted_idx.len());
                siblings_per_round.push(n_sib);

                let coset_sz = 1usize << *k_p;
                let queried_leaves = eval_queried_cosets_fp4(coeffs_p, &sorted_idx, *dom_p, *k_p);
                let before_l = w_out.buf.len();
                let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
                let mut s_pts = Vec::with_capacity(sorted_idx.len());
                let mut s_vals = Vec::with_capacity(sorted_idx.len());
                for (&idx, slice) in sorted_idx.iter().zip(queried_leaves.iter()) {
                    all_leaf_elems.extend_from_slice(slice);
                    let (folded_val, y_pt) = fold_bitrev_coset(slice, idx, *dom_p, &prev_alphas);
                    s_pts.push(Fp4::from_fp(y_pt));
                    s_vals.push(folded_val);
                }
                w_out.push_fp4(&all_leaf_elems);
                leaf_bytes_total += w_out.buf.len() - before_l;

                let before_m = w_out.buf.len();
                w_out.push_u32(sib_bytes.len() as u32);
                w_out.push_bytes(&sib_bytes);
                merkle_bytes_total += w_out.buf.len() - before_m;
                (s_pts, s_vals)
            }
        };

        // Batch all OOD + STIR shift constraints into running sumcheck via random gamma!
        let gamma = tr.challenge_fp4();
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

        // Next `k_r` sumcheck rounds on `(cur_coeffs, cur_weight)`
        let mut sc_polys = Vec::with_capacity(cfg.fold_ks[r] as usize);
        prev_alphas = run_sumcheck_rounds(
            &mut cur_coeffs,
            &mut cur_weight,
            &mut cur_sum,
            cfg.fold_ks[r],
            tr,
            &mut sc_polys,
        );
        let flat: Vec<Fp4> = sc_polys.iter().flat_map(|&(a, b)| [a, b]).collect();
        let before_sc = w_out.buf.len();
        w_out.push_fp4(&flat);
        sumcheck_ood_bytes_total += w_out.buf.len() - before_sc;
        cur_vars -= cfg.fold_ks[r];

        prev_cw = PrevCodeword::ExtFp4(coeffs_r_saved, tree_r, domain_log2_r, cfg.fold_ks[r]);
    }

    // Final Round: send final small polynomial `cur_coeffs` directly in the clear!
    let before_fp = w_out.buf.len();
    w_out.push_fp4(&cur_coeffs);
    let final_poly_bytes = w_out.buf.len() - before_fp;
    for &c in &cur_coeffs {
        tr.absorb_fp4(0x30, c);
    }

    // Final PoW + STIR queries into the last committed Merkle tree (`prev_cw`)!
    let final_pow_nonce = tr.grind_pow(cfg.pow_bits[num_rounds - 1]);
    let before_fp_pow = w_out.buf.len();
    w_out.push_u64(final_pow_nonce);
    sumcheck_ood_bytes_total += w_out.buf.len() - before_fp_pow;

    match &prev_cw {
        PrevCodeword::BaseFp(coeffs_p, tree_p, dom_p, k_p) => {
            let raw_idx = tr.challenge_indices(cfg.queries[num_rounds - 1], tree_p.height);
            let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
            unique_queries_per_round.push(sorted_idx.len());
            siblings_per_round.push(n_sib);
            let coset_sz = 1usize << *k_p;
            let queried_leaves = eval_queried_cosets_fp(coeffs_p, &sorted_idx, *dom_p, *k_p);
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
        PrevCodeword::ExtFp4(coeffs_p, tree_p, dom_p, k_p) => {
            let raw_idx = tr.challenge_indices(cfg.queries[num_rounds - 1], tree_p.height);
            let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
            unique_queries_per_round.push(sorted_idx.len());
            siblings_per_round.push(n_sib);
            let coset_sz = 1usize << *k_p;
            let queried_leaves = eval_queried_cosets_fp4(coeffs_p, &sorted_idx, *dom_p, *k_p);
            let before_l = w_out.buf.len();
            let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
            for slice in &queried_leaves {
                all_leaf_elems.extend_from_slice(slice);
            }
            w_out.push_fp4(&all_leaf_elems);
            leaf_bytes_total += w_out.buf.len() - before_l;
            let before_m = w_out.buf.len();
            w_out.push_u32(sib_bytes.len() as u32);
            w_out.push_bytes(&sib_bytes);
            merkle_bytes_total += w_out.buf.len() - before_m;
        }
    }

    // Wipe folded witness polynomial buffers before returning!
    zeroize_fp4(&mut cur_coeffs);
    if let PrevCodeword::ExtFp4(mut c_prev, _, _, _) = prev_cw {
        zeroize_fp4(&mut c_prev);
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

/// Independent Verifier: takes ONLY public `(cfg, journal, root0, z, claimed_v, proof_bytes)`.
/// Checks EVERY sumcheck round, EVERY PoW nonce, EVERY Octopus Merkle path, EVERY folded coset,
/// EVERY final-polynomial STIR consistency check, and the EXACT final combined sumcheck inner product!
pub fn whir_verify(
    cfg: &WhirConfig,
    journal: &[u8],
    root0: &[u8; 32],
    z: &[Fp4],
    claimed_v: Fp4,
    proof_bytes: &[u8],
) -> Result<usize, &'static str> {
    let mut tr = Transcript::new(b"bip32-pq-zkp:whir-pcs:v2");
    tr.absorb_bytes(0x01, journal);
    whir_verify_chained(cfg, &mut tr, root0, z, claimed_v, None, proof_bytes)
}

/// Independent Chained-Transcript WHIR Verifier (supports optional batched sparse linear claim).
pub fn whir_verify_chained(
    cfg: &WhirConfig,
    tr: &mut Transcript,
    root0: &[u8; 32],
    z: &[Fp4],
    claimed_v: Fp4,
    extra_sparse: Option<(&[(usize, Fp4)], Fp4)>,
    proof_bytes: &[u8],
) -> Result<usize, &'static str> {
    let num_rounds = cfg.fold_ks.len();
    let mut rd = ProofReader::new(proof_bytes);
    absorb_whir_config(tr, cfg);
    tr.absorb_bytes(0x02, &root0[0..cfg.digest_bytes]);
    for &zi in z {
        tr.absorb_fp4(0x03, zi);
    }
    tr.absorb_fp4(0x04, claimed_v);

    let mut cur_sum = claimed_v;
    let mut cur_vars = cfg.num_vars;
    let mut all_alphas: Vec<Fp4> = Vec::with_capacity(cfg.num_vars as usize);
    let mut verifier_hashes = 0usize;

    // Record every linear constraint added to W so verifier evaluates W_final in O(m) without 2^m blowup!
    enum ConstraintKind {
        FullPoint(Vec<Fp4>),
        UnivariatePow(Fp4),
        SparseTerms(Vec<(usize, Fp4)>),
    }
    struct RecordedConstraint {
        start_var: usize,
        coeff: Fp4,
        kind: ConstraintKind,
    }
    let mut constraints: Vec<RecordedConstraint> = vec![RecordedConstraint {
        start_var: 0,
        coeff: Fp4::ONE,
        kind: ConstraintKind::FullPoint(z.to_vec()),
    }];
    if let Some((terms, extra_val)) = extra_sparse {
        tr.absorb_fp4(0x06, extra_val);
        let gamma_extra = tr.challenge_fp4();
        constraints.push(RecordedConstraint {
            start_var: 0,
            coeff: gamma_extra,
            kind: ConstraintKind::SparseTerms(terms.to_vec()),
        });
        cur_sum += gamma_extra * extra_val;
    }

    // Helper: verify k sumcheck rounds
    let verify_sc = |rd: &mut ProofReader,
                     tr: &mut Transcript,
                     cur_sum: &mut Fp4,
                     all_alphas: &mut Vec<Fp4>,
                     k: u32|
     -> Result<Vec<Fp4>, &'static str> {
        let flat = rd.read_fp4((k as usize) * 2)?;
        let mut alphas = Vec::with_capacity(k as usize);
        for pair in flat.chunks_exact(2) {
            let g0 = pair[0];
            let g2 = pair[1];
            let g1 = *cur_sum - g0;
            tr.absorb_fp4(0x10, g0);
            tr.absorb_fp4(0x11, g2);
            let alpha = tr.challenge_fp4();
            *cur_sum = eval_deg2_from_012(g0, g1, g2, alpha);
            alphas.push(alpha);
            all_alphas.push(alpha);
        }
        Ok(alphas)
    };

    // Round 0 sumcheck
    let mut prev_alphas = verify_sc(&mut rd, tr, &mut cur_sum, &mut all_alphas, cfg.fold_ks[0])?;
    let mut prev_root = *root0;
    let mut prev_dom_log2 = cfg.num_vars + cfg.inv_rate_log2s[0];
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
            ood_pts.push(challenge_ood_fp4(tr));
        }
        let ood_vals = rd.read_fp4(cfg.ood_samples)?;
        for &v in &ood_vals {
            tr.absorb_fp4(0x21, v);
        }

        let pow_nonce = rd.read_u64()?;
        tr.verify_pow(pow_nonce, cfg.pow_bits[r - 1])?;
        verifier_hashes += 1;

        let prev_height = prev_dom_log2 - prev_k;
        let mut sorted_idx = tr.challenge_indices(cfg.queries[r - 1], prev_height);
        sorted_idx.sort_unstable();
        sorted_idx.dedup();
        let n_uniq = sorted_idx.len();
        let coset_sz = 1usize << prev_k;

        let mut leaf_hashes = Vec::with_capacity(n_uniq);
        let mut shift_pts = Vec::with_capacity(n_uniq);
        let mut shift_vals = Vec::with_capacity(n_uniq);

        if prev_is_base {
            let flat_leaves = rd.read_fp(n_uniq * coset_sz)?;
            let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
            for (i, &idx) in sorted_idx.iter().enumerate() {
                let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
                packed.clear();
                pack_fp_slice(slice, &mut packed);
                leaf_hashes.push(hash_leaf_hw(0x01, &packed));
                verifier_hashes += (packed.len() + 64) / 64;
                let as_fp4: Vec<Fp4> = slice.iter().map(|&x| Fp4::from_fp(x)).collect();
                let (folded_val, y_pt) = fold_bitrev_coset(&as_fp4, idx, prev_dom_log2, &prev_alphas);
                shift_pts.push(Fp4::from_fp(y_pt));
                shift_vals.push(folded_val);
            }
        } else {
            let flat_leaves = rd.read_fp4(n_uniq * coset_sz)?;
            let mut packed = Vec::with_capacity((coset_sz * 4 * 31 + 7) / 8);
            for (i, &idx) in sorted_idx.iter().enumerate() {
                let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
                packed.clear();
                pack_fp4_slice(slice, &mut packed);
                leaf_hashes.push(hash_leaf_hw(0x02, &packed));
                verifier_hashes += (packed.len() + 64) / 64;
                let (folded_val, y_pt) = fold_bitrev_coset(slice, idx, prev_dom_log2, &prev_alphas);
                shift_pts.push(Fp4::from_fp(y_pt));
                shift_vals.push(folded_val);
            }
        }

        let sib_len = rd.read_u32()? as usize;
        let sib_bytes = rd.read_bytes(sib_len)?;
        verifier_hashes += verify_octopus(
            &prev_root,
            prev_height,
            cfg.digest_bytes,
            &sorted_idx,
            &leaf_hashes,
            sib_bytes,
        )?;

        // Record batched constraints + update running sumcheck target
        let start_var = all_alphas.len();
        let gamma = tr.challenge_fp4();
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

        prev_alphas = verify_sc(&mut rd, tr, &mut cur_sum, &mut all_alphas, cfg.fold_ks[r])?;
        prev_root = root_r;
        prev_dom_log2 = cur_vars + cfg.inv_rate_log2s[r];
        prev_k = cfg.fold_ks[r];
        prev_is_base = false;
        cur_vars -= cfg.fold_ks[r];
    }

    // Read final small polynomial in the clear
    let final_len = 1usize << cur_vars;
    let final_coeffs = rd.read_fp4(final_len)?;
    for &c in &final_coeffs {
        tr.absorb_fp4(0x30, c);
    }

    // Final PoW + STIR check against last Merkle tree `prev_root`!
    let final_pow_nonce = rd.read_u64()?;
    tr.verify_pow(final_pow_nonce, cfg.pow_bits[num_rounds - 1])?;
    verifier_hashes += 1;

    let prev_height = prev_dom_log2 - prev_k;
    let mut sorted_idx = tr.challenge_indices(cfg.queries[num_rounds - 1], prev_height);
    sorted_idx.sort_unstable();
    sorted_idx.dedup();
    let n_uniq = sorted_idx.len();
    let coset_sz = 1usize << prev_k;

    let mut leaf_hashes = Vec::with_capacity(n_uniq);
    if prev_is_base {
        let flat_leaves = rd.read_fp(n_uniq * coset_sz)?;
        let mut packed = Vec::with_capacity((coset_sz * 31 + 7) / 8);
        for (i, &idx) in sorted_idx.iter().enumerate() {
            let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
            packed.clear();
            pack_fp_slice(slice, &mut packed);
            leaf_hashes.push(hash_leaf_hw(0x01, &packed));
            verifier_hashes += (packed.len() + 64) / 64;
            let as_fp4: Vec<Fp4> = slice.iter().map(|&x| Fp4::from_fp(x)).collect();
            let (folded_val, y_pt) = fold_bitrev_coset(&as_fp4, idx, prev_dom_log2, &prev_alphas);
            let expected_val = eval_univariate_fp4(&final_coeffs, Fp4::from_fp(y_pt));
            if folded_val != expected_val {
                return Err("whir: final STIR evaluation mismatch");
            }
        }
    } else {
        let flat_leaves = rd.read_fp4(n_uniq * coset_sz)?;
        let mut packed = Vec::with_capacity((coset_sz * 4 * 31 + 7) / 8);
        for (i, &idx) in sorted_idx.iter().enumerate() {
            let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
            packed.clear();
            pack_fp4_slice(slice, &mut packed);
            leaf_hashes.push(hash_leaf_hw(0x02, &packed));
            verifier_hashes += (packed.len() + 64) / 64;
            let (folded_val, y_pt) = fold_bitrev_coset(slice, idx, prev_dom_log2, &prev_alphas);
            let expected_val = eval_univariate_fp4(&final_coeffs, Fp4::from_fp(y_pt));
            if folded_val != expected_val {
                return Err("whir: final STIR evaluation mismatch");
            }
        }
    }

    let sib_len = rd.read_u32()? as usize;
    let sib_bytes = rd.read_bytes(sib_len)?;
    verifier_hashes += verify_octopus(
        &prev_root,
        prev_height,
        cfg.digest_bytes,
        &sorted_idx,
        &leaf_hashes,
        sib_bytes,
    )?;

    rd.ensure_eof()?;

    // Final Exact Sumcheck Consistency Check (ZERO extra sumcheck bytes!):
    // Verify `sum_c coeff_c * prefix_c(all_alphas) * final_coeffs(u_c_tail) == cur_sum`!
    let folded_vars = all_alphas.len();
    assert_eq!(folded_vars + (cur_vars as usize), cfg.num_vars as usize);

    let mut expected_sum = Fp4::ZERO;
    for con in &constraints {
        match &con.kind {
            ConstraintKind::FullPoint(pt) => {
                let mut prefix = con.coeff;
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    prefix *= (Fp4::ONE - a) + a * pt[i];
                }
                let tail_eval = eval_multilinear_fp4(&final_coeffs, &pt[folded_vars..]);
                expected_sum += prefix * tail_eval;
            }
            ConstraintKind::UnivariatePow(y) => {
                let mut prefix = con.coeff;
                let mut y_pow = *y;
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    prefix *= (Fp4::ONE - a) + a * y_pow;
                    y_pow = y_pow.sq();
                }
                // Remaining `cur_vars` powers `[y_pow, y_pow^2, ...]` -> identical to `eval_univariate(final_coeffs, y_pow)`!
                let tail_eval = eval_univariate_fp4(&final_coeffs, y_pow);
                expected_sum += prefix * tail_eval;
            }
            ConstraintKind::SparseTerms(terms) => {
                let lo_mask = (1usize << folded_vars) - 1;
                let mut acc = Fp4::ZERO;
                for &(idx, c) in terms {
                    let lo = idx & lo_mask;
                    let hi = idx >> folded_vars;
                    let mut eq_lo = Fp4::ONE;
                    for b in 0..folded_vars {
                        let a = all_alphas[b];
                        if ((lo >> b) & 1) == 1 {
                            eq_lo *= a;
                        } else {
                            eq_lo *= Fp4::ONE - a;
                        }
                    }
                    acc += c * eq_lo * final_coeffs[hi];
                }
                expected_sum += con.coeff * acc;
            }
        }
    }

    if expected_sum != cur_sum {
        return Err("whir: final sumcheck inner-product mismatch!");
    }

    Ok(verifier_hashes)
}

// ============================================================================
// BATCHED 2-POLYNOMIAL WHIR PCS (Shared Round 1+ Merkle Trees, PoW & FinalPoly!)
// ============================================================================
// Embeds `poly_b` (`m_b = m_a - delta` vars) as `f_{b,even}(Y) = f_b(Y^{2^delta})` in `RS[H_{m_a+r_0}, 2^{m_a}]`!
// - `tree_a` has domain `2^{m_a + r_0}`, fold `k_0` -> `2^{m_a + r_0 - k_0}` leaves
// - `tree_b` has domain `2^{m_b + r_0}`, fold `k_0 - delta` -> EXACT SAME `2^{m_a + r_0 - k_0}` leaves & EXACT SAME coset points `y_j`!
// - Round 1+ commits ONLY ONE combined polynomial `F^{(1)} = f_a^{(1)} + (eta * prod_{i<delta}(1-alpha_i)) * f_b^{(1)}`!

/// Commit a secondary polynomial `coeffs_b` (`len = 2^(cfg.num_vars - delta)`) with aligned leaf count!
pub fn whir_commit_sub(
    cfg: &WhirConfig,
    delta: u32,
    coeffs_b: &[Fp],
) -> (Vec<Fp>, OctopusMerkleTree, [u8; 32]) {
    assert!(delta < cfg.fold_ks[0], "batch2 requires fold_ks[0] > delta");
    let m_b = cfg.num_vars - delta;
    assert_eq!(coeffs_b.len(), 1usize << m_b);
    let domain_log2 = m_b + cfg.inv_rate_log2s[0];
    let mut evals_br = vec![Fp::ZERO; 1usize << domain_log2];
    evals_br[..coeffs_b.len()].copy_from_slice(coeffs_b);
    ntt_dif_fp_bitrev(&mut evals_br);
    let tree_b = commit_fp_codeword(&evals_br, cfg.fold_ks[0] - delta, cfg.digest_bytes);
    let root_b = tree_b.root();
    (evals_br, tree_b, root_b)
}

/// Evaluate `f_a([0; delta] ++ z_b)` directly from strided entries `coeffs_a[j << delta]`.
fn eval_multilinear_strided_fp(coeffs_a: &[Fp], delta: u32, z_b: &[Fp4]) -> Fp4 {
    let w = build_pow_eq_table(z_b);
    let mut acc = Fp4::ZERO;
    for (j, &wj) in w.iter().enumerate() {
        acc += wj.scale_fp(coeffs_a[j << delta]);
    }
    acc
}

/// **Batched 2-Polynomial WHIR Prover**: simultaneously opens `poly_a(z_a) == claim_a` AND `poly_b(z_b) == claim_b`
/// sharing ALL Round 1+ Merkle trees, OOD samples, PoW grinding, and FinalPoly!
#[allow(clippy::too_many_arguments)]
pub fn whir_prove_batch2(
    cfg: &WhirConfig,
    delta: u32,
    journal_72: &[u8; 72],
    coeffs_a: &[Fp],
    evals_a: &[Fp],
    tree_a: &OctopusMerkleTree,
    z_a: &[Fp4],
    claim_a: Fp4,
    coeffs_b: &[Fp],
    evals_b: &[Fp],
    tree_b: &OctopusMerkleTree,
    z_b: &[Fp4],
    claim_b: Fp4,
) -> (Vec<u8>, WhirBenchResult) {
    let t_prove = Instant::now();
    let num_rounds = cfg.fold_ks.len();
    assert!(num_rounds >= 2, "batch2 requires at least 2 WHIR rounds");
    assert!(delta < cfg.fold_ks[0]);
    assert_eq!(z_a.len(), cfg.num_vars as usize);
    assert_eq!(z_b.len(), (cfg.num_vars - delta) as usize);
    assert_eq!(tree_a.height, tree_b.height, "aligned leaf count required");

    let d_us = delta as usize;
    let cross_b_at_a = eval_multilinear_fp(coeffs_b, &z_a[d_us..]);
    let cross_a_at_b = eval_multilinear_strided_fp(coeffs_a, delta, z_b);

    let mut tr = Transcript::new(b"bip32-pq-zkp:whir-pcs-batch2:v1");
    tr.absorb_bytes(0x01, journal_72);
    let root_a = tree_a.root();
    let root_b = tree_b.root();
    tr.absorb_bytes(0x02, &root_a[0..cfg.digest_bytes]);
    tr.absorb_bytes(0x03, &root_b[0..cfg.digest_bytes]);
    for &zi in z_a { tr.absorb_fp4(0x04, zi); }
    tr.absorb_fp4(0x05, claim_a);
    for &zi in z_b { tr.absorb_fp4(0x06, zi); }
    tr.absorb_fp4(0x07, claim_b);
    tr.absorb_fp4(0x08, cross_b_at_a);
    tr.absorb_fp4(0x09, cross_a_at_b);

    let eta = tr.challenge_fp4();
    let gamma_pt = tr.challenge_fp4();

    let mut w_out = ProofWriter::new();
    let mut merkle_bytes_total = 0usize;
    let mut leaf_bytes_total = 0usize;
    let mut sumcheck_ood_bytes_total = 0usize;
    let mut unique_queries_per_round = Vec::with_capacity(num_rounds);
    let mut siblings_per_round = Vec::with_capacity(num_rounds);

    let before_cross = w_out.buf.len();
    w_out.push_fp4(&[cross_b_at_a, cross_a_at_b]);
    sumcheck_ood_bytes_total += w_out.buf.len() - before_cross;

    // Build combined polynomial `F = f_a + eta * f_{b,even}` & combined weight `W = pow(z_a) + gamma_pt * pow([0;delta]++z_b)`!
    let mut cur_coeffs: Vec<Fp4> = coeffs_a.iter().map(|&c| Fp4::from_fp(c)).collect();
    for (j, &cb) in coeffs_b.iter().enumerate() {
        cur_coeffs[j << d_us] += eta.scale_fp(cb);
    }
    let mut cur_weight = build_pow_eq_table(z_a);
    let wb = build_pow_eq_table(z_b);
    for (j, &wj) in wb.iter().enumerate() {
        cur_weight[j << d_us] += gamma_pt * wj;
    }
    let mut cur_sum = (claim_a + eta * cross_b_at_a) + gamma_pt * (cross_a_at_b + eta * claim_b);
    let mut cur_vars = cfg.num_vars;

    // Round 0 sumcheck (`k_0` rounds)
    let mut prev_alphas = {
        let mut sc_polys = Vec::with_capacity(cfg.fold_ks[0] as usize);
        let alphas = run_sumcheck_rounds(
            &mut cur_coeffs, &mut cur_weight, &mut cur_sum, cfg.fold_ks[0], &mut tr, &mut sc_polys,
        );
        let flat: Vec<Fp4> = sc_polys.iter().flat_map(|&(a, b)| [a, b]).collect();
        let before = w_out.buf.len();
        w_out.push_fp4(&flat);
        sumcheck_ood_bytes_total += w_out.buf.len() - before;
        cur_vars -= cfg.fold_ks[0];
        alphas
    };

    enum PrevCw<'a> {
        PairBase {
            evals_a: &'a [Fp], tree_a: &'a OctopusMerkleTree, dom_a: u32, k_a: u32,
            evals_b: &'a [Fp], tree_b: &'a OctopusMerkleTree, dom_b: u32, k_b: u32,
        },
        SingleExt(Vec<Fp4>, OctopusMerkleTree, u32, u32),
    }
    let mut prev_cw = PrevCw::PairBase {
        evals_a, tree_a, dom_a: cfg.num_vars + cfg.inv_rate_log2s[0], k_a: cfg.fold_ks[0],
        evals_b, tree_b, dom_b: (cfg.num_vars - delta) + cfg.inv_rate_log2s[0], k_b: cfg.fold_ks[0] - delta,
    };

    // Intermediate rounds `r = 1 .. num_rounds` (Round 1 opens BOTH tree_a & tree_b; Round 2+ opens 1 shared tree!)
    for r in 1..num_rounds {
        let domain_log2_r = cur_vars + cfg.inv_rate_log2s[r];
        let mut evals_r = vec![Fp4::ZERO; 1usize << domain_log2_r];
        evals_r[..cur_coeffs.len()].copy_from_slice(&cur_coeffs);
        ntt_dif_fp4_bitrev(&mut evals_r);
        let tree_r = commit_fp4_codeword(&evals_r, cfg.fold_ks[r], cfg.digest_bytes);
        let root_r = tree_r.root();

        let before_meta = w_out.buf.len();
        w_out.push_bytes(&root_r[0..cfg.digest_bytes]);
        tr.absorb_bytes(0x20, &root_r[0..cfg.digest_bytes]);

        let mut ood_pts = Vec::with_capacity(cfg.ood_samples);
        let mut ood_vals = Vec::with_capacity(cfg.ood_samples);
        for _ in 0..cfg.ood_samples {
            let z_ood = tr.challenge_fp4();
            let v_ood = eval_univariate_fp4(&cur_coeffs, z_ood);
            ood_pts.push(z_ood);
            ood_vals.push(v_ood);
        }
        w_out.push_fp4(&ood_vals);
        for &v in &ood_vals { tr.absorb_fp4(0x21, v); }

        let pow_nonce = tr.grind_pow(cfg.pow_bits[r - 1]);
        w_out.push_u64(pow_nonce);
        sumcheck_ood_bytes_total += w_out.buf.len() - before_meta;

        let (shift_pts, shift_vals) = match &prev_cw {
            PrevCw::PairBase { evals_a: ea, tree_a: ta, dom_a, k_a, evals_b: eb, tree_b: tb, dom_b, k_b } => {
                let raw_idx = tr.challenge_indices(cfg.queries[r - 1], ta.height);
                let (sorted_idx, sib_a, n_sib_a) = ta.open_octopus(&raw_idx);
                let (sorted_idx_b, sib_b, n_sib_b) = tb.open_octopus(&raw_idx);
                debug_assert_eq!(sorted_idx, sorted_idx_b);
                unique_queries_per_round.push(sorted_idx.len());
                siblings_per_round.push(n_sib_a + n_sib_b);

                let mut scale_b = Fp4::ONE;
                for i in 0..d_us { scale_b *= Fp4::ONE - prev_alphas[i]; }
                let eta_b = eta * scale_b;

                let coset_a = 1usize << *k_a;
                let coset_b = 1usize << *k_b;
                let before_l = w_out.buf.len();
                let mut leaves_a = Vec::with_capacity(sorted_idx.len() * coset_a);
                let mut leaves_b = Vec::with_capacity(sorted_idx.len() * coset_b);
                let mut s_pts = Vec::with_capacity(sorted_idx.len());
                let mut s_vals = Vec::with_capacity(sorted_idx.len());
                for &idx in &sorted_idx {
                    let sa = &ea[idx * coset_a..(idx + 1) * coset_a];
                    let sb = &eb[idx * coset_b..(idx + 1) * coset_b];
                    leaves_a.extend_from_slice(sa);
                    leaves_b.extend_from_slice(sb);
                    let fa: Vec<Fp4> = sa.iter().map(|&x| Fp4::from_fp(x)).collect();
                    let fb: Vec<Fp4> = sb.iter().map(|&x| Fp4::from_fp(x)).collect();
                    let (va, ya) = fold_bitrev_coset(&fa, idx, *dom_a, &prev_alphas);
                    let (vb, yb) = fold_bitrev_coset(&fb, idx, *dom_b, &prev_alphas[d_us..]);
                    debug_assert_eq!(ya, yb, "aligned batch2 coset point mismatch!");
                    s_pts.push(Fp4::from_fp(ya));
                    s_vals.push(va + eta_b * vb);
                }
                w_out.push_fp(&leaves_a);
                w_out.push_fp(&leaves_b);
                leaf_bytes_total += w_out.buf.len() - before_l;

                let before_m = w_out.buf.len();
                w_out.push_u32(sib_a.len() as u32);
                w_out.push_bytes(&sib_a);
                w_out.push_u32(sib_b.len() as u32);
                w_out.push_bytes(&sib_b);
                merkle_bytes_total += w_out.buf.len() - before_m;
                (s_pts, s_vals)
            }
            PrevCw::SingleExt(evals_p, tree_p, dom_p, k_p) => {
                let raw_idx = tr.challenge_indices(cfg.queries[r - 1], tree_p.height);
                let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
                unique_queries_per_round.push(sorted_idx.len());
                siblings_per_round.push(n_sib);

                let coset_sz = 1usize << *k_p;
                let before_l = w_out.buf.len();
                let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
                let mut s_pts = Vec::with_capacity(sorted_idx.len());
                let mut s_vals = Vec::with_capacity(sorted_idx.len());
                for &idx in &sorted_idx {
                    let slice = &evals_p[idx * coset_sz..(idx + 1) * coset_sz];
                    all_leaf_elems.extend_from_slice(slice);
                    let (folded_val, y_pt) = fold_bitrev_coset(slice, idx, *dom_p, &prev_alphas);
                    s_pts.push(Fp4::from_fp(y_pt));
                    s_vals.push(folded_val);
                }
                w_out.push_fp4(&all_leaf_elems);
                leaf_bytes_total += w_out.buf.len() - before_l;

                let before_m = w_out.buf.len();
                w_out.push_u32(sib_bytes.len() as u32);
                w_out.push_bytes(&sib_bytes);
                merkle_bytes_total += w_out.buf.len() - before_m;
                (s_pts, s_vals)
            }
        };

        let gamma = tr.challenge_fp4();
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

        let mut sc_polys = Vec::with_capacity(cfg.fold_ks[r] as usize);
        prev_alphas = run_sumcheck_rounds(
            &mut cur_coeffs, &mut cur_weight, &mut cur_sum, cfg.fold_ks[r], &mut tr, &mut sc_polys,
        );
        let flat: Vec<Fp4> = sc_polys.iter().flat_map(|&(a, b)| [a, b]).collect();
        let before_sc = w_out.buf.len();
        w_out.push_fp4(&flat);
        sumcheck_ood_bytes_total += w_out.buf.len() - before_sc;
        cur_vars -= cfg.fold_ks[r];

        prev_cw = PrevCw::SingleExt(evals_r, tree_r, domain_log2_r, cfg.fold_ks[r]);
    }

    // Final Round: send ONE shared final polynomial + ONE final Octopus opening!
    let before_fp = w_out.buf.len();
    w_out.push_fp4(&cur_coeffs);
    let final_poly_bytes = w_out.buf.len() - before_fp;
    for &c in &cur_coeffs { tr.absorb_fp4(0x30, c); }

    let final_pow_nonce = tr.grind_pow(cfg.pow_bits[num_rounds - 1]);
    let before_fp_pow = w_out.buf.len();
    w_out.push_u64(final_pow_nonce);
    sumcheck_ood_bytes_total += w_out.buf.len() - before_fp_pow;

    if let PrevCw::SingleExt(evals_p, tree_p, _dom_p, k_p) = &prev_cw {
        let raw_idx = tr.challenge_indices(cfg.queries[num_rounds - 1], tree_p.height);
        let (sorted_idx, sib_bytes, n_sib) = tree_p.open_octopus(&raw_idx);
        unique_queries_per_round.push(sorted_idx.len());
        siblings_per_round.push(n_sib);
        let coset_sz = 1usize << *k_p;
        let before_l = w_out.buf.len();
        let mut all_leaf_elems = Vec::with_capacity(sorted_idx.len() * coset_sz);
        for &idx in &sorted_idx {
            all_leaf_elems.extend_from_slice(&evals_p[idx * coset_sz..(idx + 1) * coset_sz]);
        }
        w_out.push_fp4(&all_leaf_elems);
        leaf_bytes_total += w_out.buf.len() - before_l;
        let before_m = w_out.buf.len();
        w_out.push_u32(sib_bytes.len() as u32);
        w_out.push_bytes(&sib_bytes);
        merkle_bytes_total += w_out.buf.len() - before_m;
    } else {
        unreachable!();
    }

    // Wipe folded witness polynomial buffers before returning!
    zeroize_fp4(&mut cur_coeffs);
    if let PrevCw::SingleExt(mut c_prev, _, _, _) = prev_cw {
        zeroize_fp4(&mut c_prev);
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

/// Independent Verifier for **Batched 2-Polynomial WHIR**!
#[allow(clippy::too_many_arguments)]
pub fn whir_verify_batch2(
    cfg: &WhirConfig,
    delta: u32,
    journal_72: &[u8; 72],
    root_a: &[u8; 32],
    z_a: &[Fp4],
    claim_a: Fp4,
    root_b: &[u8; 32],
    z_b: &[Fp4],
    claim_b: Fp4,
    proof_bytes: &[u8],
) -> Result<usize, &'static str> {
    let num_rounds = cfg.fold_ks.len();
    if num_rounds < 2 || delta >= cfg.fold_ks[0] {
        return Err("whir-b2: invalid config/delta");
    }
    let d_us = delta as usize;
    let mut rd = ProofReader::new(proof_bytes);
    let cross = rd.read_fp4(2)?;
    let (cross_b_at_a, cross_a_at_b) = (cross[0], cross[1]);

    let mut tr = Transcript::new(b"bip32-pq-zkp:whir-pcs-batch2:v1");
    tr.absorb_bytes(0x01, journal_72);
    tr.absorb_bytes(0x02, &root_a[0..cfg.digest_bytes]);
    tr.absorb_bytes(0x03, &root_b[0..cfg.digest_bytes]);
    for &zi in z_a { tr.absorb_fp4(0x04, zi); }
    tr.absorb_fp4(0x05, claim_a);
    for &zi in z_b { tr.absorb_fp4(0x06, zi); }
    tr.absorb_fp4(0x07, claim_b);
    tr.absorb_fp4(0x08, cross_b_at_a);
    tr.absorb_fp4(0x09, cross_a_at_b);

    let eta = tr.challenge_fp4();
    let gamma_pt = tr.challenge_fp4();

    let mut cur_sum = (claim_a + eta * cross_b_at_a) + gamma_pt * (cross_a_at_b + eta * claim_b);
    let mut cur_vars = cfg.num_vars;
    let mut all_alphas: Vec<Fp4> = Vec::with_capacity(cfg.num_vars as usize);
    let mut verifier_hashes = 0usize;

    enum CKind { FullPoint(Vec<Fp4>), UnivariatePow(Fp4) }
    struct RecCon { start_var: usize, coeff: Fp4, kind: CKind }

    let mut z_b_ext = Vec::with_capacity(cfg.num_vars as usize);
    for _ in 0..d_us { z_b_ext.push(Fp4::ZERO); }
    z_b_ext.extend_from_slice(z_b);

    let mut constraints: Vec<RecCon> = vec![
        RecCon { start_var: 0, coeff: Fp4::ONE, kind: CKind::FullPoint(z_a.to_vec()) },
        RecCon { start_var: 0, coeff: gamma_pt, kind: CKind::FullPoint(z_b_ext) },
    ];

    let verify_sc = |rd: &mut ProofReader, tr: &mut Transcript, cur_sum: &mut Fp4, all_alphas: &mut Vec<Fp4>, k: u32| -> Result<Vec<Fp4>, &'static str> {
        let flat = rd.read_fp4((k as usize) * 2)?;
        let mut alphas = Vec::with_capacity(k as usize);
        for pair in flat.chunks_exact(2) {
            let (g0, g2) = (pair[0], pair[1]);
            let g1 = *cur_sum - g0;
            tr.absorb_fp4(0x10, g0);
            tr.absorb_fp4(0x11, g2);
            let alpha = tr.challenge_fp4();
            *cur_sum = eval_deg2_from_012(g0, g1, g2, alpha);
            alphas.push(alpha);
            all_alphas.push(alpha);
        }
        Ok(alphas)
    };

    let mut prev_alphas = verify_sc(&mut rd, &mut tr, &mut cur_sum, &mut all_alphas, cfg.fold_ks[0])?;
    let mut prev_root = *root_a;
    let mut prev_dom_log2 = cfg.num_vars + cfg.inv_rate_log2s[0];
    let mut prev_k = cfg.fold_ks[0];
    cur_vars -= cfg.fold_ks[0];

    for r in 1..num_rounds {
        let root_r_slice = rd.read_bytes(cfg.digest_bytes)?;
        let mut root_r = [0u8; 32];
        root_r[0..cfg.digest_bytes].copy_from_slice(root_r_slice);
        tr.absorb_bytes(0x20, &root_r[0..cfg.digest_bytes]);

        let mut ood_pts = Vec::with_capacity(cfg.ood_samples);
        for _ in 0..cfg.ood_samples { ood_pts.push(tr.challenge_fp4()); }
        let ood_vals = rd.read_fp4(cfg.ood_samples)?;
        for &v in &ood_vals { tr.absorb_fp4(0x21, v); }

        let pow_nonce = rd.read_u64()?;
        tr.verify_pow(pow_nonce, cfg.pow_bits[r - 1])?;
        verifier_hashes += 1;

        let prev_height = prev_dom_log2 - prev_k;
        let mut sorted_idx = tr.challenge_indices(cfg.queries[r - 1], prev_height);
        sorted_idx.sort_unstable();
        sorted_idx.dedup();
        let n_uniq = sorted_idx.len();

        let mut shift_pts = Vec::with_capacity(n_uniq);
        let mut shift_vals = Vec::with_capacity(n_uniq);

        if r == 1 {
            // Open BOTH `root_a` and `root_b` at the exact same `sorted_idx` and combine via `eta * scale_b`!
            let k_a = prev_k;
            let k_b = prev_k - delta;
            let dom_a = prev_dom_log2;
            let dom_b = prev_dom_log2 - delta;
            let coset_a = 1usize << k_a;
            let coset_b = 1usize << k_b;

            let flat_a = rd.read_fp(n_uniq * coset_a)?;
            let flat_b = rd.read_fp(n_uniq * coset_b)?;
            let mut lh_a = Vec::with_capacity(n_uniq);
            let mut lh_b = Vec::with_capacity(n_uniq);
            let mut packed = Vec::with_capacity((coset_a * 31 + 7) / 8);

            let mut scale_b = Fp4::ONE;
            for i in 0..d_us { scale_b *= Fp4::ONE - prev_alphas[i]; }
            let eta_b = eta * scale_b;

            for (i, &idx) in sorted_idx.iter().enumerate() {
                let sa = &flat_a[i * coset_a..(i + 1) * coset_a];
                packed.clear();
                pack_fp_slice(sa, &mut packed);
                lh_a.push(hash_leaf_hw(0x01, &packed));
                verifier_hashes += (packed.len() + 64) / 64;

                let sb = &flat_b[i * coset_b..(i + 1) * coset_b];
                packed.clear();
                pack_fp_slice(sb, &mut packed);
                lh_b.push(hash_leaf_hw(0x01, &packed));
                verifier_hashes += (packed.len() + 64) / 64;

                let fa: Vec<Fp4> = sa.iter().map(|&x| Fp4::from_fp(x)).collect();
                let fb: Vec<Fp4> = sb.iter().map(|&x| Fp4::from_fp(x)).collect();
                let (va, ya) = fold_bitrev_coset(&fa, idx, dom_a, &prev_alphas);
                let (vb, yb) = fold_bitrev_coset(&fb, idx, dom_b, &prev_alphas[d_us..]);
                if ya != yb { return Err("whir-b2: coset point mismatch"); }
                shift_pts.push(Fp4::from_fp(ya));
                shift_vals.push(va + eta_b * vb);
            }

            let sib_a_len = rd.read_u32()? as usize;
            let sib_a = rd.read_bytes(sib_a_len)?;
            verifier_hashes += verify_octopus(root_a, prev_height, cfg.digest_bytes, &sorted_idx, &lh_a, sib_a)?;

            let sib_b_len = rd.read_u32()? as usize;
            let sib_b = rd.read_bytes(sib_b_len)?;
            verifier_hashes += verify_octopus(root_b, prev_height, cfg.digest_bytes, &sorted_idx, &lh_b, sib_b)?;
        } else {
            let coset_sz = 1usize << prev_k;
            let flat_leaves = rd.read_fp4(n_uniq * coset_sz)?;
            let mut leaf_hashes = Vec::with_capacity(n_uniq);
            let mut packed = Vec::with_capacity((coset_sz * 4 * 31 + 7) / 8);
            for (i, &idx) in sorted_idx.iter().enumerate() {
                let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
                packed.clear();
                pack_fp4_slice(slice, &mut packed);
                leaf_hashes.push(hash_leaf_hw(0x02, &packed));
                verifier_hashes += (packed.len() + 64) / 64;
                let (folded_val, y_pt) = fold_bitrev_coset(slice, idx, prev_dom_log2, &prev_alphas);
                shift_pts.push(Fp4::from_fp(y_pt));
                shift_vals.push(folded_val);
            }
            let sib_len = rd.read_u32()? as usize;
            let sib_bytes = rd.read_bytes(sib_len)?;
            verifier_hashes += verify_octopus(&prev_root, prev_height, cfg.digest_bytes, &sorted_idx, &leaf_hashes, sib_bytes)?;
        }

        let start_var = all_alphas.len();
        let gamma = tr.challenge_fp4();
        let mut g_pow = gamma;
        for (&pt, &val) in ood_pts.iter().zip(ood_vals.iter()) {
            constraints.push(RecCon { start_var, coeff: g_pow, kind: CKind::UnivariatePow(pt) });
            cur_sum += g_pow * val;
            g_pow *= gamma;
        }
        for (&pt, &val) in shift_pts.iter().zip(shift_vals.iter()) {
            constraints.push(RecCon { start_var, coeff: g_pow, kind: CKind::UnivariatePow(pt) });
            cur_sum += g_pow * val;
            g_pow *= gamma;
        }

        prev_alphas = verify_sc(&mut rd, &mut tr, &mut cur_sum, &mut all_alphas, cfg.fold_ks[r])?;
        prev_root = root_r;
        prev_dom_log2 = cur_vars + cfg.inv_rate_log2s[r];
        prev_k = cfg.fold_ks[r];
        cur_vars -= cfg.fold_ks[r];
    }

    let final_len = 1usize << cur_vars;
    let final_coeffs = rd.read_fp4(final_len)?;
    for &c in &final_coeffs { tr.absorb_fp4(0x30, c); }

    let final_pow_nonce = rd.read_u64()?;
    tr.verify_pow(final_pow_nonce, cfg.pow_bits[num_rounds - 1])?;
    verifier_hashes += 1;

    let prev_height = prev_dom_log2 - prev_k;
    let mut sorted_idx = tr.challenge_indices(cfg.queries[num_rounds - 1], prev_height);
    sorted_idx.sort_unstable();
    sorted_idx.dedup();
    let n_uniq = sorted_idx.len();
    let coset_sz = 1usize << prev_k;

    let flat_leaves = rd.read_fp4(n_uniq * coset_sz)?;
    let mut leaf_hashes = Vec::with_capacity(n_uniq);
    let mut packed = Vec::with_capacity((coset_sz * 4 * 31 + 7) / 8);
    for (i, &idx) in sorted_idx.iter().enumerate() {
        let slice = &flat_leaves[i * coset_sz..(i + 1) * coset_sz];
        packed.clear();
        pack_fp4_slice(slice, &mut packed);
        leaf_hashes.push(hash_leaf_hw(0x02, &packed));
        verifier_hashes += (packed.len() + 64) / 64;
        let (folded_val, y_pt) = fold_bitrev_coset(slice, idx, prev_dom_log2, &prev_alphas);
        let expected_val = eval_univariate_fp4(&final_coeffs, Fp4::from_fp(y_pt));
        if folded_val != expected_val {
            return Err("whir-b2: final STIR evaluation mismatch");
        }
    }

    let sib_len = rd.read_u32()? as usize;
    let sib_bytes = rd.read_bytes(sib_len)?;
    verifier_hashes += verify_octopus(&prev_root, prev_height, cfg.digest_bytes, &sorted_idx, &leaf_hashes, sib_bytes)?;
    rd.ensure_eof()?;

    let folded_vars = all_alphas.len();
    let mut expected_sum = Fp4::ZERO;
    for con in &constraints {
        match &con.kind {
            CKind::FullPoint(pt) => {
                let mut prefix = con.coeff;
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    prefix *= (Fp4::ONE - a) + a * pt[i];
                }
                expected_sum += prefix * eval_multilinear_fp4(&final_coeffs, &pt[folded_vars..]);
            }
            CKind::UnivariatePow(y) => {
                let mut prefix = con.coeff;
                let mut y_pow = *y;
                for i in con.start_var..folded_vars {
                    let a = all_alphas[i];
                    prefix *= (Fp4::ONE - a) + a * y_pow;
                    y_pow = y_pow.sq();
                }
                expected_sum += prefix * eval_univariate_fp4(&final_coeffs, y_pow);
            }
        }
    }
    if expected_sum != cur_sum {
        return Err("whir-b2: final sumcheck inner-product mismatch!");
    }

    Ok(verifier_hashes)
}

// ============================================================================
// End-to-End Real Benchmark + 6 Adversarial Forgery Tests
// ============================================================================

/// Run the REAL WHIR prover + independent verifier + 6 adversarial tamper tests
/// directly on the exact optimizer-discovered `WhirConfig` schedules!
pub fn run_real_whir_configs(
    journal_72: &[u8; 72],
    witness_fp: &[Fp],
    configs: &[WhirConfig],
) -> Vec<WhirBenchResult> {
    assert_eq!(witness_fp.len(), 1usize << 15);

    // Build deterministic verifier challenge point z ∈ F_{p^4}^15 from journal
    let mut z_tr = Transcript::new(b"bip32-pq-zkp:eval-point:v1");
    z_tr.absorb_bytes(0x00, journal_72);
    let z: Vec<Fp4> = (0..15).map(|_| z_tr.challenge_fp4()).collect();
    let claimed_v = eval_multilinear_fp(witness_fp, &z);

    let mut results = Vec::with_capacity(configs.len());
    for (idx, cfg) in configs.iter().enumerate() {
        let t_c = Instant::now();
        let (tree0, root0) = whir_commit(cfg, witness_fp);
        let commit_ms = t_c.elapsed().as_secs_f64() * 1000.0;

        let (proof, mut res) = whir_prove(cfg, journal_72, witness_fp, &tree0, &z, claimed_v);
        res.commit_ms = commit_ms;

        let t_v = Instant::now();
        let v_hashes = whir_verify(cfg, journal_72, &root0, &z, claimed_v, &proof)
            .expect("honest real WHIR proof MUST verify!");
        res.verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
        res.verifier_hashes = v_hashes;

        // On first config, run 6 adversarial forgery/tamper tests!
        if idx == 0 {
            assert!(
                whir_verify(cfg, journal_72, &root0, &z, claimed_v + Fp4::ONE, &proof).is_err(),
                "must reject wrong evaluation v!"
            );
            let mut bad_j = *journal_72;
            bad_j[10] ^= 0x01;
            assert!(
                whir_verify(cfg, &bad_j, &root0, &z, claimed_v, &proof).is_err(),
                "must reject tampered journal!"
            );
            let mut bad_p = proof.clone();
            bad_p[5] ^= 0x01;
            assert!(
                whir_verify(cfg, journal_72, &root0, &z, claimed_v, &bad_p).is_err(),
                "must reject tampered sumcheck!"
            );
            let mut bad_mid = proof.clone();
            let mid = proof.len() / 2;
            bad_mid[mid] ^= 0x80;
            assert!(
                whir_verify(cfg, journal_72, &root0, &z, claimed_v, &bad_mid).is_err(),
                "must reject tampered mid-proof!"
            );
            let mut bad_end = proof.clone();
            let last = proof.len() - 3;
            bad_end[last] ^= 0x04;
            assert!(
                whir_verify(cfg, journal_72, &root0, &z, claimed_v, &bad_end).is_err(),
                "must reject tampered Merkle sibling!"
            );
            let mut bad_trail = proof.clone();
            bad_trail.push(0x00);
            assert!(
                whir_verify(cfg, journal_72, &root0, &z, claimed_v, &bad_trail).is_err(),
                "must reject trailing bytes!"
            );
        }

        results.push(res);
    }

    results
}
