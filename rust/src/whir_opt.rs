//! 18-Core Hardware-Calibrated Exact-Wire WHIR + Octopus Merged Merkle Pareto Optimizer
//! with Asymmetric Per-Round PoW Grinding & Automatic Lean 4 + Real-Prover Config Export!
//!
//! Directly models the EXACT binary serialization of `whir_pcs.rs`:
//! - Tight 31-bit / 155-bit KoalaBear `Fp`/`Fp5` field packing
//! - Degree-2 compressed sumcheck `(g(0), g(2))`
//! - Final small polynomial in the clear (`2^m_final` Fp5 elems, `m_final ∈ 4..=8`)
//! - 1-to-4 WHIR rounds with `k ∈ 2..=7`, `inv_rate ∈ 2^2..2^12`, asymmetric per-round PoW!

use crate::whir_pcs::{StrictSksSchedule, WhirConfig};
use std::thread;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Regime {
    JohnsonBound,
    CapacityBound,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecurityModel {
    ClassicalROM,
    QuantumQROM,
}

#[derive(Clone, Debug)]
pub struct WhirRound {
    pub domain_log2: u32,
    pub inv_rate: u32,
    pub inv_rate_log2: u32,
    pub fold_k: u32,
    pub queries: u32,
    pub pow_bits: u32,
    pub merkle_height: u32,
}

#[derive(Clone, Debug)]
pub struct WhirCandidate {
    pub name: &'static str,
    pub num_vars: u32,
    pub regime: Regime,
    pub model: SecurityModel,
    pub target_bits: u32,
    pub digest_bytes: usize,
    pub ood_samples: usize,
    pub rounds: Vec<WhirRound>,
    pub final_vars: u32,
    pub final_poly_bytes: usize,
    pub total_bytes_worst: usize,
    pub total_bytes_expected: usize,
    pub est_prover_ms: f64,
}

impl WhirCandidate {
    /// Convert directly into an executable `WhirConfig` for the REAL 18-core Rust prover & verifier!
    pub fn to_whir_config(&self, name: &'static str, fast_pow_cap: Option<u32>) -> WhirConfig {
        WhirConfig {
            name,
            num_vars: self.num_vars,
            digest_bytes: self.digest_bytes,
            ood_samples: self.ood_samples,
            fold_ks: self.rounds.iter().map(|r| r.fold_k).collect(),
            inv_rate_log2s: self.rounds.iter().map(|r| r.inv_rate_log2).collect(),
            queries: self.rounds.iter().map(|r| r.queries as usize).collect(),
            pow_bits: self
                .rounds
                .iter()
                .map(|r| match fast_pow_cap {
                    Some(cap) => r.pow_bits.min(cap),
                    None => r.pow_bits,
                })
                .collect(),
            sks: None,
        }
    }
}

/// Conservative per-round soundness margin accounting for:
/// 1. Multi-round union bound (`ceil(log2(R))` bits across `R` WHIR rounds)
/// 2. Johnson list-decoding proximity-radius slack `η` (`+1` bit for `JohnsonBound`)
#[inline]
pub fn round_soundness_margin(num_rounds: usize, regime: Regime) -> u32 {
    let union_bits = num_rounds.max(1).next_power_of_two().trailing_zeros();
    let slack_bits = match regime {
        Regime::JohnsonBound => 1,
        Regime::CapacityBound => 0,
    };
    union_bits + slack_bits
}

/// Minimum integer query count `q` satisfying the EXACT soundness inequality:
///
/// - `ClassicalROM`: single-attempt classical pass probability is `2^-(query_bits + pow_bits)`,
///   requiring `query_bits + pow_bits >= target_bits`:
///   * Capacity: `r * q >= target_bits - pow_bits`
///   * Johnson:  `(r * q) / 2 >= target_bits - pow_bits`  <=>  `r * q >= 2 * (target_bits - pow_bits)`
///
/// - `QuantumQROM` (joint Grover search over `(pow_nonce, query_indices)`):
///   A quantum adversary runs Grover over the combined grinding + query success predicate, which
///   has classical pass probability `2^-(query_bits + pow_bits)`, achieving square-root speedup
///   to `(query_bits + pow_bits) / 2` quantum bits. Reaching `>= target_bits` quantum security
///   therefore requires `query_bits + pow_bits >= 2 * target_bits` (e.g., `>= 200` classical bits
///   plus union/slack margin for `Pq100`!):
///   * Capacity: `r * q >= 2 * target_bits - pow_bits`
///   * Johnson:  `r * q >= 2 * (2 * target_bits - pow_bits)`
///
/// NOTE on honest end-to-end QROM bounds (`pq100` over KoalaBear `F_{p^5}` + SHA-256):
/// This query+PoW schedule achieves `>= 100`-bit **joint-Grover QROM security on the STIR
/// query+PoW rounds** under the proven Johnson query rate. End-to-end QROM security across the
/// full system (`F_{p^5}` + 256-bit SHA-256 + `n = 16` SHRINCS) is strictly bounded by:
/// - **~76-bit Grover** on 0-PoW `F_{p^5}` sumcheck rounds (**~67.6-bit** CMS19 state-restoration),
/// - **BCIKS20 `F_{p^5}` proximity-gap algebraic ceiling**: `> 2^-91` classical / `> 2^-45.5` QROM
///   over `|F_{p^5}| ≈ 2^154.96` at domain size `|L| = 2^26` (full proven BCIKS20 algebraic
///   soundness requires moving to `F_{p^7}` (`|F_{p^7}| ≈ 2^216.9`) for `Cl128` or `F_{p^9}`
///   (`|F_{p^9}| ≈ 2^278.9`) for QROM `Pq100`),
/// - **85.3-bit BHT** quantum collision bound on 256-bit SHA-256 Merkle commitments, and
#[inline]
pub fn min_queries_exact(
    regime: Regime,
    model: SecurityModel,
    inv_rate_log2: u32,
    pow_bits: u32,
    target_bits: u32,
) -> u32 {
    let classical_req = match model {
        SecurityModel::ClassicalROM => target_bits.saturating_sub(pow_bits),
        SecurityModel::QuantumQROM => (2 * target_bits).saturating_sub(pow_bits),
    };
    if classical_req == 0 {
        return 1;
    }
    let num = match regime {
        Regime::CapacityBound => classical_req,
        Regime::JohnsonBound => 2 * classical_req,
    };
    (num + inv_rate_log2 - 1) / inv_rate_log2
}

/// Provable worst-case Octopus merged Merkle sibling count (matches Lean `octopusMaxSiblings`).
#[inline]
pub fn octopus_worst_case(h: u32, q: u32) -> usize {
    if q == 0 || h == 0 {
        return 0;
    }
    let mut best = (q as usize) * (h as usize);
    let mut t = 1u32;
    while t <= h && (1u32 << t) <= q {
        let val = ((1usize << t) - 1) + (q as usize) * ((h - t) as usize);
        if val < best {
            best = val;
        }
        t += 1;
    }
    best
}

/// Exact analytical expected Octopus merged Merkle sibling count for `q` uniform leaf queries.
pub fn octopus_expected(h: u32, q: u32) -> f64 {
    if q == 0 || h == 0 {
        return 0.0;
    }
    let qf = q as f64;
    let mut sum = 0.0f64;
    for d in 1..=h {
        let p_sub = 0.5f64.powi(d as i32);
        let p_pair = 2.0 * p_sub;
        let prob_exact_one = (1.0 - p_sub).powf(qf) - (1.0 - p_pair).powf(qf);
        let n_nodes_at_d = 2.0f64.powi(d as i32);
        sum += n_nodes_at_d * prob_exact_one.max(0.0);
    }
    sum
}

#[inline]
fn packed_fp_bytes(count: usize) -> usize {
    (count * 31 + 7) / 8
}

#[inline]
fn packed_fp5_bytes(count: usize) -> usize {
    (count * 5 * 31 + 7) / 8
}

/// Evaluate one exact WHIR wire schedule matching `whir_pcs.rs` byte-for-byte!
fn evaluate_exact_wire(
    num_vars: u32,
    regime: Regime,
    model: SecurityModel,
    target_bits: u32,
    digest_bytes: usize,
    ood_samples: usize,
    fold_ks: &[u32],
    inv_rate_log2s: &[u32],
    pow_bits: &[u32],
    hw_sha256_mhps: f64,
    max_prover_ms: f64,
) -> Option<WhirCandidate> {
    let n_rounds = fold_ks.len();
    let total_folded: u32 = fold_ks.iter().sum();
    if total_folded >= num_vars {
        return None;
    }
    let final_vars = num_vars - total_folded;
    let min_final_vars = if num_vars >= 17 { 5 } else { 3 };
    if final_vars < min_final_vars || final_vars > 8 {
        return None;
    }

    let mut cur_vars = num_vars;
    let mut rounds: Vec<WhirRound> = Vec::with_capacity(n_rounds);
    let mut total_merkle_worst = 0usize;
    let mut total_merkle_exp = 0.0f64;
    let mut total_leaf_bytes = 0usize;
    let mut meta_bytes = 0usize;
    let mut prover_hash_ops = 0.0f64;
    let mut pow_hash_ops = 0.0f64;
    let mut ntt_ops = 0.0f64;

    let max_dom_log2 = if num_vars >= 20 { 29 } else { 27 };
    for r in 0..n_rounds {
        let k = fold_ks[r];
        let inv_r_log2 = inv_rate_log2s[r];
        let domain_log2 = cur_vars + inv_r_log2;
        if domain_log2 > max_dom_log2 || domain_log2 <= k {
            return None; // Multi-coset KoalaBear up to 2^27..2^29 (disjoint cosets of H_24)!
        }
        // WHIR domain must strictly shrink across rounds
        if r > 0 && domain_log2 >= rounds[r - 1].domain_log2 {
            return None;
        }
        let merkle_height = domain_log2 - k;
        if merkle_height < 6 {
            return None;
        }
        let eff_target = target_bits + round_soundness_margin(n_rounds, regime);
        let queries = min_queries_exact(regime, model, inv_r_log2, pow_bits[r], eff_target);
        if (queries as usize) * 4 >= (1usize << merkle_height) {
            return None;
        }

        let coset_sz = 1usize << k;
        let leaf_bytes = if r == 0 {
            packed_fp_bytes((queries as usize) * coset_sz)
        } else {
            packed_fp5_bytes((queries as usize) * coset_sz)
        };
        let oct_worst = octopus_worst_case(merkle_height, queries);
        let oct_exp = octopus_expected(merkle_height, queries);

        // Sumcheck bytes for this round: k pairs (g0, g2) = 2*k Fp5 elems
        meta_bytes += packed_fp5_bytes((k as usize) * 2);
        // Root + OOD for intermediate rounds r >= 1
        if r >= 1 {
            meta_bytes += digest_bytes + packed_fp5_bytes(ood_samples);
        }
        // PoW nonce (8B) + sibling len prefix (4B)
        meta_bytes += 12;

        total_merkle_worst += oct_worst * digest_bytes;
        total_merkle_exp += oct_exp * (digest_bytes as f64);
        total_leaf_bytes += leaf_bytes;

        let single_leaf_bytes = if r == 0 {
            packed_fp_bytes(coset_sz)
        } else {
            packed_fp5_bytes(coset_sz)
        };
        let num_leaves = (1u64 << merkle_height) as f64;
        prover_hash_ops += num_leaves * (1.0 + ((single_leaf_bytes + 64) / 64) as f64);
        pow_hash_ops += 2.0f64.powi(pow_bits[r] as i32);
        let dom_sz = (1u64 << domain_log2) as f64;
        ntt_ops += dom_sz * (domain_log2 as f64) * if r == 0 { 1.0 } else { 5.0 };

        rounds.push(WhirRound {
            domain_log2,
            inv_rate: 1u32 << inv_r_log2,
            inv_rate_log2: inv_r_log2,
            fold_k: k,
            queries,
            pow_bits: pow_bits[r],
            merkle_height,
        });

        cur_vars -= k;
    }

    // Compact 3.125% subcube HVZK-WHIR multi-round joint-rank capacity guard (`log_w >= 18`, 1,024 subcubes):
    //   1. `fold_ks[0] ∈ 4..=8` so each 16-Fp subcube stays inside one Round-0 fold block -> 1,024 blind `f_1` coords.
    //   2. `queries[0] + 4 <= 16384 / 2^{k_0}` so Layer-1 exact Fp kernel Gaussian elimination has >= 4 surplus cols/block.
    //   3. Total Layer-2 `f_1`-and-later revealed Fp5 rows (including `K_0/16 * q_0` quarter-folded Round-0 rows,
    //      upper Round-0 sumcheck rounds `2*(k_0 - 4)`, and `SC3` `poly_w(r_w)`) `<= 960` (`>= 64` below `1,024`).
    //   4. Final-round revealed Fp5 rows `<= 7/8 * min(n_last, 1024)` so `f_last` stays strictly surjective.
    if num_vars >= 17 {
        let max_k0 = if num_vars == 17 { 7 } else { 8 };
        if fold_ks[0] < 4 || fold_ks[0] > max_k0 {
            return None;
        }
        let r0_per_res = 16384usize >> fold_ks[0];
        if (rounds[0].queries as usize) + 8 > r0_per_res {
            return None;
        }
        let r0_subblocks = 1usize << (fold_ks[0] - 4);
        let mut f1_rows = (rounds[0].queries as usize) * r0_subblocks
            + 2 * (fold_ks[0] as usize - 4)
            + 1; // +1 for SC3 `poly_w(r_w)`
        for r in 1..n_rounds {
            let k_r = rounds[r].fold_k as usize;
            let q_r = rounds[r].queries as usize;
            f1_rows += q_r * ((1usize << k_r) - 1) + 2 * k_r + ood_samples;
        }
        f1_rows += 1usize << final_vars;
        if f1_rows > 960 {
            return None;
        }
        let k_last = rounds[n_rounds - 1].fold_k as usize;
        let q_last = rounds[n_rounds - 1].queries as usize;
        let n_last = 1usize << (final_vars as usize + k_last);
        let flast_rows = (1usize << final_vars) + q_last * ((1usize << k_last) - 1) + 2 * k_last + ood_samples;
        let flast_blinds = n_last.min(1024);
        if flast_rows * 8 > flast_blinds * 7 {
            return None;
        }
    }

    let final_poly_bytes = packed_fp5_bytes(1usize << final_vars);
    let sha_ops_per_ms = hw_sha256_mhps * 1_000.0;
    let est_prover_ms =
        (pow_hash_ops / sha_ops_per_ms)
        + (prover_hash_ops / (sha_ops_per_ms * 0.5))
        + (ntt_ops / 6_000_000.0)
        + 4.0;

    if est_prover_ms > max_prover_ms {
        return None;
    }

    let total_bytes_worst = meta_bytes + total_leaf_bytes + total_merkle_worst + final_poly_bytes;
    let total_bytes_expected =
        meta_bytes + total_leaf_bytes + (total_merkle_exp.ceil() as usize) + final_poly_bytes;

    Some(WhirCandidate {
        name: "GKR+WHIR (31b KoalaBear)",
        num_vars,
        regime,
        model,
        target_bits,
        digest_bytes,
        ood_samples,
        rounds,
        final_vars,
        final_poly_bytes,
        total_bytes_worst,
        total_bytes_expected,
        est_prover_ms,
    })
}

/// Multi-core parallel sweep across `R ∈ {2, 3}` WHIR rounds, `k ∈ {2..8}`, `r ∈ {2..15}`,
/// and **asymmetric per-round PoW grinding** (`pow ∈ {20..29}`)!
/// Minimizes **expected REAL serialized proof bytes** under `est_prover_ms <= max_prover_ms`!
pub fn optimize_whir_exact_wire(
    num_vars: u32,
    regime: Regime,
    model: SecurityModel,
    target_bits: u32,
    digest_bytes: usize,
    hw_sha256_mhps: f64,
    max_prover_ms: f64,
) -> (WhirCandidate, usize) {
    // Build compact list of (fold_ks, inv_rate_log2s) structural skeletons
    let mut skeletons: Vec<(Vec<u32>, Vec<u32>)> = Vec::new();

    // 2-round skeletons: fold [k0, k1], final_vars = num_vars - k0 - k1 in 3..=8
    for k0 in 3u32..=8 {
        for k1 in 2u32..=8 {
            if k0 + k1 + 3 <= num_vars && k0 + k1 + 8 >= num_vars {
                for r0 in 2u32..=8 {
                    for r1 in (r0 + 1)..=(r0 + k0 - 1).min(14) {
                        skeletons.push((vec![k0, k1], vec![r0, r1]));
                    }
                }
            }
        }
    }

    // 3-round skeletons: fold [k0, k1, k2], final_vars in 3..=8
    for k0 in 3u32..=7 {
        for k1 in 2u32..=6 {
            for k2 in 2u32..=5 {
                if k0 + k1 + k2 + 3 <= num_vars && k0 + k1 + k2 + 8 >= num_vars {
                    for r0 in 2u32..=8 {
                        for r1 in (r0 + 1)..=(r0 + k0 - 1).min(12) {
                            for r2 in (r1 + 1)..=(r1 + k1 - 1).min(15) {
                                skeletons.push((vec![k0, k1, k2], vec![r0, r1, r2]));
                            }
                        }
                    }
                }
            }
        }
    }

    let pow_choices: &[u32] = &[20, 22, 24, 25, 26, 27, 28, 29];
    let n_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
    let chunk_sz = (skeletons.len() + n_threads - 1) / n_threads;

    let mut best: Option<WhirCandidate> = None;
    let mut evaluated = 0usize;

    thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in skeletons.chunks(chunk_sz) {
            handles.push(s.spawn(move || {
                let mut local_best: Option<WhirCandidate> = None;
                let mut local_cnt = 0usize;
                for (ks, rs) in chunk {
                    if ks.len() == 2 {
                        for &p0 in pow_choices {
                            for &p1 in pow_choices {
                                if p1 > p0 { continue; } // Round 0 is most expensive per query -> p0 >= p1
                                local_cnt += 1;
                                if let Some(c) = evaluate_exact_wire(
                                    num_vars, regime, model, target_bits, digest_bytes, 2,
                                    ks, rs, &[p0, p1], hw_sha256_mhps, max_prover_ms,
                                ) {
                                    let better = match &local_best {
                                        None => true,
                                        Some(b) => c.total_bytes_expected < b.total_bytes_expected,
                                    };
                                    if better { local_best = Some(c); }
                                }
                            }
                        }
                    } else {
                        for &p0 in pow_choices {
                            for &p1 in pow_choices {
                                if p1 > p0 { continue; }
                                for &p2 in pow_choices {
                                    if p2 > p1 { continue; }
                                    local_cnt += 1;
                                    if let Some(c) = evaluate_exact_wire(
                                        num_vars, regime, model, target_bits, digest_bytes, 2,
                                        ks, rs, &[p0, p1, p2], hw_sha256_mhps, max_prover_ms,
                                    ) {
                                        let better = match &local_best {
                                            None => true,
                                            Some(b) => c.total_bytes_expected < b.total_bytes_expected,
                                        };
                                        if better { local_best = Some(c); }
                                    }
                                }
                            }
                        }
                    }
                }
                (local_best, local_cnt)
            }));
        }
        for h in handles {
            let (lb, lc) = h.join().unwrap();
            evaluated += lc;
            if let Some(c) = lb {
                let better = match &best {
                    None => true,
                    Some(b) => c.total_bytes_expected < b.total_bytes_expected,
                };
                if better { best = Some(c); }
            }
        }
    });

    if let Some(winner) = best {
        return (winner, evaluated);
    }

    // Slow-CPU fallback (e.g. small VMs without HW SHA-256): relax prover time cap & allow lower PoW!
    let fallback_pows: &[u32] = &[12, 16, 20];
    let mut fallback_best: Option<WhirCandidate> = None;
    for (ks, rs) in &skeletons {
        for &p in fallback_pows {
            let pows = vec![p; ks.len()];
            if let Some(c) = evaluate_exact_wire(
                num_vars, regime, model, target_bits, digest_bytes, 2,
                ks, rs, &pows, hw_sha256_mhps, f64::INFINITY,
            ) {
                let better = match &fallback_best {
                    None => true,
                    Some(b) => c.est_prover_ms < b.est_prover_ms,
                };
                if better {
                    fallback_best = Some(c);
                }
            }
        }
    }
    (fallback_best.expect("at least one feasible exact-wire WHIR schedule"), evaluated)
}

/// Automatically emit `Bip32PqLean/GeneratedCert.lean` certifying ALL legacy schedules
/// AND ALL 10-part Zero-Gap Explicit `BCHKS25` Mixed-Field Strict-QROM schedules!
pub fn render_lean_cert(named_cands: &[(&str, &WhirCandidate)]) -> String {
    render_lean_cert_full(named_cands, &[])
}

// ============================================================================
// 10-Part Zero-Gap Explicit BCHKS25 Theorem 1.5 Firewall (`BigUint`, Zero Overflow!)
// Mirrors `Bip32PqLean/ZeroGapQrom.lean::checkZeroGapProtocol` BIT-FOR-BIT!
// ============================================================================

pub const KOALA_P_U64: u64 = 0x7f00_0001;
pub const LOGUP_DENOM_BOUND: u64 = 70_000;
const MAX_SKS_STEPS_U64: u64 = crate::transcript::Transcript::MAX_SKS_STEPS;

/// Exact zero-dependency arbitrary-precision unsigned integer (little-endian `u64` limbs, no trailing zeros).
/// Never truncates or wraps on overflow, matching Lean 4 `Nat` and Python `int` identically!
#[derive(Clone, PartialEq, Eq)]
struct BigUint(Vec<u64>);

impl BigUint {
    #[inline]
    fn zero() -> Self {
        Self(Vec::new())
    }

    #[inline]
    fn one() -> Self {
        Self(vec![1])
    }

    #[inline]
    fn from_u64(x: u64) -> Self {
        if x == 0 {
            Self::zero()
        } else {
            Self(vec![x])
        }
    }

    #[inline]
    fn normalize(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn add(&self, rhs: &Self) -> Self {
        let n = self.0.len().max(rhs.0.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u128 = 0;
        for i in 0..n {
            let a = self.0.get(i).copied().unwrap_or(0) as u128;
            let b = rhs.0.get(i).copied().unwrap_or(0) as u128;
            let s = a + b + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self(out)
    }

    fn checked_sub_u64(&self, rhs: u64) -> Option<Self> {
        if rhs == 0 {
            return Some(self.clone());
        }
        let mut out = self.0.clone();
        let mut borrow: u128 = rhs as u128;
        for limb in out.iter_mut() {
            if borrow == 0 {
                break;
            }
            let cur = *limb as u128;
            if cur >= borrow {
                *limb = (cur - borrow) as u64;
                borrow = 0;
            } else {
                *limb = ((1u128 << 64) + cur - borrow) as u64;
                borrow = 1;
            }
        }
        if borrow != 0 {
            return None;
        }
        let mut res = Self(out);
        res.normalize();
        Some(res)
    }

    fn mul_u64(&self, rhs: u64) -> Self {
        if self.0.is_empty() || rhs == 0 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.0.len() + 1);
        let mut carry: u128 = 0;
        let r = rhs as u128;
        for &limb in &self.0 {
            let prod = (limb as u128) * r + carry;
            out.push(prod as u64);
            carry = prod >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self(out)
    }

    fn mul(&self, rhs: &Self) -> Self {
        if self.0.is_empty() || rhs.0.is_empty() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.0.len() + rhs.0.len()];
        for (i, &ai) in self.0.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let a = ai as u128;
            let mut carry: u128 = 0;
            for (j, &bj) in rhs.0.iter().enumerate() {
                let prod = a * (bj as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + rhs.0.len()] = carry as u64;
        }
        let mut res = Self(out);
        res.normalize();
        res
    }

    fn shl(&self, bits: u32) -> Self {
        if self.0.is_empty() || bits == 0 {
            return self.clone();
        }
        let word_shift = (bits / 64) as usize;
        let bit_shift = bits % 64;
        let mut out = vec![0u64; self.0.len() + word_shift + usize::from(bit_shift > 0)];
        if bit_shift == 0 {
            out[word_shift..word_shift + self.0.len()].copy_from_slice(&self.0);
        } else {
            let mut carry = 0u64;
            for (i, &w) in self.0.iter().enumerate() {
                out[word_shift + i] = (w << bit_shift) | carry;
                carry = w >> (64 - bit_shift);
            }
            if carry != 0 {
                out[word_shift + self.0.len()] = carry;
            }
        }
        let mut res = Self(out);
        res.normalize();
        res
    }

    fn pow_u64(base: u64, exp: u32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        if base == 0 {
            return Self::zero();
        }
        let mut acc = Self::one();
        let mut b = Self::from_u64(base);
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&b);
            }
            e >>= 1;
            if e > 0 {
                b = b.mul(&b);
            }
        }
        acc
    }

    fn pow_self(&self, exp: u32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        if self.0.is_empty() {
            return Self::zero();
        }
        let mut acc = Self::one();
        let mut b = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&b);
            }
            e >>= 1;
            if e > 0 {
                b = b.mul(&b);
            }
        }
        acc
    }

    #[inline]
    fn le(&self, other: &Self) -> bool {
        if self.0.len() != other.0.len() {
            return self.0.len() < other.0.len();
        }
        for (&a, &b) in self.0.iter().rev().zip(other.0.iter().rev()) {
            if a != b {
                return a < b;
            }
        }
        true
    }
}

#[inline]
pub fn isqrt_ceil_u64(n: u64) -> u64 {
    let mut r = (n as f64).sqrt().floor() as u64;
    while r.saturating_mul(r) < n {
        r += 1;
    }
    while r > 0 && (r - 1).saturating_mul(r - 1) >= n {
        r -= 1;
    }
    r
}

/// Exact QRAM & depth model governing the QROM Merkle collision binding term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QramModel {
    UnlimitedQramUnboundedDepth,
    MemoryBounded56,
    NistMaxDepth64UnlimitedQram,
    NistMaxDepth64Qram(u32),
}

#[derive(Clone, Debug)]
pub struct ZeroGapWhirRound {
    pub dom_base_log2: u32,
    pub coset_count: usize,
    pub base_rate_log2: u32,
    pub sqrt_r_ceil: u64,
    pub fold_k: u32,
    pub bchks_m: u32,
    pub fold_ts: Vec<u64>,
    pub shift_t: u64,
    pub ood_samples: usize,
    pub t_eff: u64,
    pub k_branches: u32,
    pub p_pow: u64,
    pub queries: usize,
}

#[derive(Clone, Debug)]
pub struct ZeroGapProtocolSpec {
    pub name: &'static str,
    pub work_bits: u32,
    pub depth_cap_bits: u32,
    pub c_num: u64,
    pub c_den: u64,
    pub log_w: u32,
    pub logup_denom: u64,
    pub ext_gkr: u32,
    pub ext_pcs: u32,
    pub digest_bits: u32,
    pub qram_model: QramModel,
    pub sc9_t: u64,
    pub sc5_t: u64,
    pub sc3_t: u64,
    pub sc2_gkr_t: u64,
    pub sc2_pcs_t: u64,
    pub logup_t: u64,
    pub batch_t: u64,
    pub final_vars: u32,
    pub rounds: Vec<ZeroGapWhirRound>,
}

/// Exact division-free `BCHKS25` Theorem 1.5 numerator `48 * E_line(n, R, m)` matching Lean `bchks25LineNum48`.
#[inline]
fn bchks25_line_num48(n: u64, inv_r: u64, sqrt_r_ceil: u64, m: u32) -> BigUint {
    let two_m1 = 2u64 * (m as u64) + 1;
    let m5 = BigUint::pow_u64(two_m1, 5);
    let term_24 = BigUint::from_u64(24u64 * two_m1);
    let inner = m5.mul_u64(inv_r).add(&term_24).mul_u64(n).add(&term_24);
    inner.mul_u64(sqrt_r_ceil)
}

/// Decimal string of `bchks25_line_num48` for 3-way Lean 4 / Rust / Python differential oracle testing.
pub fn bchks25_line_num48_dec(n: u64, inv_r: u64, sqrt_r_ceil: u64, m: u32) -> String {
    let mut limbs = bchks25_line_num48(n, inv_r, sqrt_r_ceil, m).0;
    if limbs.iter().all(|&x| x == 0) {
        return "0".to_string();
    }
    let mut digits = Vec::new();
    while limbs.iter().any(|&x| x != 0) {
        let mut rem: u128 = 0;
        for w in limbs.iter_mut().rev() {
            let cur = (rem << 64) | (*w as u128);
            *w = (cur / 10) as u64;
            rem = cur % 10;
        }
        digits.push((b'0' + rem as u8) as char);
    }
    digits.into_iter().rev().collect()
}

/// Exact 10-Part Zero-Gap Explicit `BCHKS25` Firewall verifier (bit-exact mirror of
/// `Bip32PqLean/ZeroGapQrom.lean::checkZeroGapProtocol`)!
pub fn validate_zero_gap_spec(s: &ZeroGapProtocolSpec) -> Result<(), String> {
    if s.ext_gkr > s.ext_pcs {
        return Err("zero-gap: ext_gkr must be <= ext_pcs".into());
    }
    if !matches!((s.ext_gkr, s.ext_pcs), (5, 5) | (5, 6) | (6, 7)) {
        return Err(format!("zero-gap: unsupported extension pair ({}, {})", s.ext_gkr, s.ext_pcs));
    }
    if s.c_den == 0 || s.c_num == 0 {
        return Err("zero-gap: c_num/c_den must be >= 1".into());
    }
    // 1. Merkle collision binding
    let merkle_ok = match s.qram_model {
        QramModel::UnlimitedQramUnboundedDepth => 3 * s.work_bits <= s.digest_bits,
        QramModel::MemoryBounded56 => 2 * s.work_bits + 56 <= s.digest_bits,
        QramModel::NistMaxDepth64UnlimitedQram => 2 * s.work_bits + s.depth_cap_bits + 4 <= s.digest_bits,
        QramModel::NistMaxDepth64Qram(sb) => {
            s.work_bits + s.depth_cap_bits + sb + 4 <= s.digest_bits
                && 2 * s.work_bits + 4 <= s.digest_bits
        }
    };
    if !merkle_ok {
        return Err("zero-gap: Merkle digest_bits fails QROM collision binding".into());
    }

    // 2..7. Interactive Schwartz-Zippel + μSKS-FS directly against `KOALA_P^ext`
    let p_gkr = BigUint::pow_u64(KOALA_P_U64, s.ext_gkr);
    let p_pcs = BigUint::pow_u64(KOALA_P_U64, s.ext_pcs);
    let wd = s.work_bits + s.depth_cap_bits;
    let check_interactive = |label: &str, p_ext: &BigUint, denom: u64, t: u64| -> Result<(), String> {
        if t == 0 || t > MAX_SKS_STEPS_U64 {
            return Err(format!("zero-gap: interactive '{}' t={} out of bounds 1..={}", label, t, MAX_SKS_STEPS_U64));
        }
        let lhs = BigUint::from_u64(s.c_num).mul_u64(denom).shl(wd);
        let rhs = BigUint::from_u64(s.c_den).mul_u64(t).mul_u64(t).mul(p_ext);
        if !lhs.le(&rhs) {
            return Err(format!("zero-gap: interactive check '{}' failed (t={})", label, t));
        }
        Ok(())
    };
    if s.logup_denom == 0 {
        return Err("zero-gap: logup_denom must be >= 1".into());
    }
    check_interactive("sc9", &p_gkr, 9, s.sc9_t)?;
    check_interactive("sc5", &p_gkr, 5, s.sc5_t)?;
    check_interactive("sc3", &p_gkr, 3, s.sc3_t)?;
    check_interactive("sc2_gkr", &p_gkr, 2, s.sc2_gkr_t)?;
    check_interactive("sc2_pcs", &p_pcs, 2, s.sc2_pcs_t)?;
    check_interactive("logup", &p_gkr, s.logup_denom, s.logup_t)?;
    let batch_denom = (s.ext_gkr.saturating_sub(1)).max(1) as u64;
    check_interactive("batch", &p_pcs, batch_denom, s.batch_t)?;

    // 8. HVZK subcube blinding capacity guard (`log_w >= 17`)
    if s.rounds.is_empty() || s.rounds.len() > 16 {
        return Err("zero-gap: rounds must be in 1..=16".into());
    }
    let total_folded: u32 = s.rounds.iter().map(|r| r.fold_k).sum();
    if total_folded + s.final_vars != s.log_w {
        return Err("zero-gap: sum(fold_k) + final_vars != log_w".into());
    }
    if s.log_w >= 17 {
        let r0 = &s.rounds[0];
        let max_k0 = if s.log_w == 17 { 7 } else { 8 };
        if !(4..=max_k0).contains(&r0.fold_k) {
            return Err(format!("zero-gap HVZK: round 0 fold_k must be in 4..={}", max_k0));
        }
        if !(3..=8).contains(&s.final_vars) {
            return Err("zero-gap HVZK: final_vars must be in 3..=8".into());
        }
        if r0.queries + 8 > (16384usize >> r0.fold_k) {
            return Err("zero-gap HVZK: round 0 queries exceed Layer-1 Fp kernel capacity".into());
        }
        let extra_mixed = if s.ext_gkr < s.ext_pcs { (s.ext_gkr - 1) as usize } else { 0 };
        let r0_sub = 1usize << (r0.fold_k - 4);
        let mut f1_rows = r0.queries * r0_sub + 2 * (r0.fold_k as usize - 4) + 1 + extra_mixed;
        for r in &s.rounds[1..] {
            f1_rows += r.queries * ((1usize << r.fold_k) - 1) + 2 * (r.fold_k as usize) + r.ood_samples;
        }
        f1_rows += 1usize << s.final_vars;
        if f1_rows > 960 {
            return Err(format!("zero-gap HVZK: f1_rows {} > 960", f1_rows));
        }
        let r_last = s.rounds.last().unwrap();
        let n_last = 1usize << (s.final_vars + r_last.fold_k);
        let f_last_rows = (1usize << s.final_vars)
            + r_last.queries * ((1usize << r_last.fold_k) - 1)
            + 2 * (r_last.fold_k as usize)
            + r_last.ood_samples;
        if f_last_rows * 8 > n_last.min(1024) * 7 {
            return Err(format!("zero-gap HVZK: final round rows {} exceed 7/8 cap", f_last_rows));
        }
    }

    // 9 & 10. Per-round BCHKS25 folding + affine shift MCA + OOD + Johnson-slack query check!
    let mut cur_vars = s.log_w;
    for (r_idx, r) in s.rounds.iter().enumerate() {
        if r.k_branches == 0 || r.k_branches > 64 {
            return Err(format!("zero-gap round {}: invalid k_branches {}", r_idx, r.k_branches));
        }
        if r.queries == 0 || r.queries > 512 {
            return Err(format!("zero-gap round {}: invalid queries {} (must be 1..=512)", r_idx, r.queries));
        }
        if r.ood_samples > 32 {
            return Err(format!("zero-gap round {}: ood_samples {} exceeds 32", r_idx, r.ood_samples));
        }
        if r.coset_count == 0 || r.coset_count > 127 {
            return Err(format!("zero-gap round {}: invalid coset_count {}", r_idx, r.coset_count));
        }
        if r.dom_base_log2 > 24 || r.dom_base_log2 <= r.fold_k {
            return Err(format!("zero-gap round {}: invalid dom_base_log2 {}", r_idx, r.dom_base_log2));
        }
        if r.dom_base_log2 != cur_vars.saturating_add(r.base_rate_log2) {
            return Err(format!("zero-gap round {}: dom_base_log2 != cur_vars + base_rate_log2", r_idx));
        }
        if r.bchks_m < 3 || r.bchks_m > 1024 {
            return Err(format!("zero-gap round {}: bchks_m {} out of bounds 3..=1024", r_idx, r.bchks_m));
        }
        if r.p_pow == 0 {
            return Err(format!("zero-gap round {}: p_pow must be >= 1", r_idx));
        }
        let max_t_eff = MAX_SKS_STEPS_U64.saturating_mul(r.k_branches as u64);
        if r.t_eff == 0 || r.t_eff > max_t_eff {
            return Err(format!("zero-gap round {}: t_eff {} out of bounds 1..={}", r_idx, r.t_eff, max_t_eff));
        }
        let inv_r = (r.coset_count as u64) << r.base_rate_log2;
        if inv_r > r.sqrt_r_ceil.saturating_mul(r.sqrt_r_ceil) {
            return Err(format!("zero-gap round {}: inv_r {} > sqrt_r_ceil^2", r_idx, inv_r));
        }
        if r.fold_ts.len() != r.fold_k as usize {
            return Err(format!("zero-gap round {}: fold_ts len != fold_k", r_idx));
        }
        let kp: u64 = if s.depth_cap_bits < s.work_bits { r.k_branches as u64 } else { 1 };
        let n0 = (r.coset_count as u64) << r.dom_base_log2;
        for (step, &t_step) in r.fold_ts.iter().enumerate() {
            if t_step == 0 || t_step > max_t_eff {
                return Err(format!("zero-gap round {} step {}: fold_t {} out of bounds", r_idx, step, t_step));
            }
            let nj = n0 >> step;
            let num48 = bchks25_line_num48(nj, inv_r, r.sqrt_r_ceil, r.bchks_m);
            let lhs = num48.mul_u64(s.c_num * kp).shl(wd);
            let rhs = p_pcs.mul_u64(48 * s.c_den).mul_u64(t_step).mul_u64(t_step);
            if !lhs.le(&rhs) {
                return Err(format!("zero-gap round {} step {}: BCHKS25 folding check failed", r_idx, step));
            }
        }
        if r_idx >= 1 && r.shift_t == 0 {
            return Err(format!("zero-gap round {}: shift_t must be >= 1 for r >= 1", r_idx));
        }
        if r.shift_t > max_t_eff {
            return Err(format!("zero-gap round {}: shift_t {} exceeds max {}", r_idx, r.shift_t, max_t_eff));
        }
        if r.shift_t > 0 {
            let num48 = bchks25_line_num48(n0, inv_r, r.sqrt_r_ceil, r.bchks_m);
            let lhs = num48.mul_u64(s.c_num * kp).shl(wd);
            let rhs = p_pcs.mul_u64(48 * s.c_den).mul_u64(r.shift_t).mul_u64(r.shift_t);
            if !lhs.le(&rhs) {
                return Err(format!("zero-gap round {}: BCHKS25 affine shift MCA check failed", r_idx));
            }
        }
        if r_idx >= 1 && r.ood_samples < 2 {
            return Err(format!("zero-gap round {}: ood_samples {} < 2", r_idx, r.ood_samples));
        }
        if r.ood_samples > 0 {
            let d_r = 1u64 << (r.dom_base_log2 - r.base_rate_log2);
            let p_minus_n = p_pcs
                .checked_sub_u64(n0)
                .ok_or_else(|| format!("zero-gap round {}: domain size >= |F_pcs|", r_idx))?;
            let two_m1 = 2u64 * (r.bchks_m as u64) + 1;
            let lhs = BigUint::from_u64(s.c_num)
                .mul_u64(two_m1)
                .mul_u64(two_m1)
                .mul_u64(n0)
                .mul(&BigUint::pow_u64(d_r, (r.ood_samples - 1) as u32))
                .shl(wd);
            let rhs = BigUint::from_u64(8 * s.c_den).mul(&p_minus_n.pow_self(r.ood_samples as u32));
            if !lhs.le(&rhs) {
                return Err(format!("zero-gap round {}: OOD collision bound failed", r_idx));
            }
        }
        // Johnson-slack query bound:
        // `(cNum * kp)^2 * (2*m + 1)^(2*q) * 2^(2*(w + d)) <= cDen^2 * (2*m)^(2*q) * tEff^4 * pPow^2 * (C * 2^baseRate)^q`
        let e_l = 2 * wd;
        let e_r = r.base_rate_log2 * (r.queries as u32);
        let c_eff = s.c_num * kp;
        let two_m1 = 2u64 * (r.bchks_m as u64) + 1;
        let two_m = 2u64 * (r.bchks_m as u64);
        let lhs_c = BigUint::from_u64(c_eff)
            .mul_u64(c_eff)
            .mul(&BigUint::pow_u64(two_m1, 2 * r.queries as u32));
        let rhs_c = BigUint::from_u64(s.c_den)
            .mul_u64(s.c_den)
            .mul(&BigUint::pow_u64(two_m, 2 * r.queries as u32))
            .mul(&BigUint::pow_u64(r.t_eff, 4))
            .mul_u64(r.p_pow)
            .mul_u64(r.p_pow)
            .mul(&BigUint::pow_u64(r.coset_count as u64, r.queries as u32));
        let ok_q = if e_l <= e_r {
            lhs_c.le(&rhs_c.shl(e_r - e_l))
        } else {
            lhs_c.shl(e_l - e_r).le(&rhs_c)
        };
        if !ok_q {
            return Err(format!("zero-gap round {}: BCHKS25 Johnson-slack query bound failed", r_idx));
        }
        cur_vars -= r.fold_k;
    }

    Ok(())
}

impl ZeroGapProtocolSpec {
    /// Convert a Lean-certified `ZeroGapProtocolSpec` directly into an executable `WhirConfig`.
    /// When `fast_mode = true` (ONLY for non-strict dev inner loop!), caps `SKS-FS` lengths & PoW
    /// while preserving exact Mixed-Field, Half-Step `H_23` Multi-Coset, and proof-size geometry!
    pub fn to_whir_config(&self, fast_mode: bool) -> WhirConfig {
        let cap_t = |t: u64| if fast_mode { t.min(16) } else { t };
        let cap_p = |p: u64| if fast_mode { p.min(2) } else { p };
        let ood = self.rounds.iter().skip(1).map(|r| r.ood_samples).max().unwrap_or(2);
        WhirConfig {
            name: self.name,
            num_vars: self.log_w,
            digest_bytes: (self.digest_bits / 8) as usize,
            ood_samples: ood,
            fold_ks: self.rounds.iter().map(|r| r.fold_k).collect(),
            inv_rate_log2s: self.rounds.iter().map(|r| r.base_rate_log2).collect(),
            queries: self.rounds.iter().map(|r| r.queries).collect(),
            pow_bits: vec![0u32; self.rounds.len()],
            sks: Some(StrictSksSchedule {
                ext_gkr_deg: self.ext_gkr,
                ext_pcs_deg: self.ext_pcs,
                sc9_t: cap_t(self.sc9_t),
                sc5_t: cap_t(self.sc5_t),
                sc3_t: cap_t(self.sc3_t),
                sc2_gkr_t: cap_t(self.sc2_gkr_t),
                sc2_pcs_t: cap_t(self.sc2_pcs_t),
                logup_t: cap_t(self.logup_t),
                batch_t: cap_t(self.batch_t),
                dom_base_log2s: self.rounds.iter().map(|r| r.dom_base_log2).collect(),
                coset_counts: self.rounds.iter().map(|r| r.coset_count).collect(),
                bchks_ms: self.rounds.iter().map(|r| r.bchks_m).collect(),
                fold_ts: self
                    .rounds
                    .iter()
                    .map(|r| r.fold_ts.iter().map(|&t| cap_t(t)).collect())
                    .collect(),
                shift_ts: self.rounds.iter().map(|r| if r.shift_t == 0 { 0 } else { cap_t(r.shift_t) }).collect(),
                query_t_effs: self.rounds.iter().map(|r| cap_t(r.t_eff)).collect(),
                k_branches: self.rounds.iter().map(|r| if fast_mode { 1 } else { r.k_branches }).collect(),
                query_p_pows: self.rounds.iter().map(|r| cap_p(r.p_pow)).collect(),
            }),
        }
    }
}

/// Certified 100-bit Unbounded-Depth Zero-Gap Explicit `BCHKS25` Mixed-Field `Fp6+Fp7` (`K=16`, `256b`, `S <= 2^56`)!
/// Tuned for Step 4B 3-Bit SHA Bit-GKR + SC3-Fusion (`log_w = 18`, `~64.9 KB`, `~53 ms` verify, full HVZK!).
pub fn strict_qrom_pq100_spec(log_w: u32) -> ZeroGapProtocolSpec {
    assert_eq!(log_w, 18, "strict_qrom_pq100_spec is tuned for full BIP-86 Bit-GKR log_w = 18");
    let spec = ZeroGapProtocolSpec {
        name: "pq100-strict",
        work_bits: 100,
        depth_cap_bits: 100,
        c_num: 201,
        c_den: 100,
        log_w: 18,
        logup_denom: LOGUP_DENOM_BOUND,
        ext_gkr: 6,
        ext_pcs: 7,
        digest_bits: 256,
        qram_model: QramModel::MemoryBounded56,
        sc9_t: 558,
        sc5_t: 416,
        sc3_t: 322,
        sc2_gkr_t: 263,
        sc2_pcs_t: 1,
        logup_t: 49_156,
        batch_t: 1,
        final_vars: 8,
        rounds: vec![
            ZeroGapWhirRound {
                dom_base_log2: 23,
                coset_count: 64,
                base_rate_log2: 5,
                sqrt_r_ceil: 46,
                fold_k: 6,
                bchks_m: 6,
                fold_ts: vec![2_517_571, 1_780_192, 1_258_786, 890_096, 629_393, 445_048],
                shift_t: 0,
                ood_samples: 0,
                t_eff: 10_528_508,
                k_branches: 16,
                p_pow: 12,
                queries: 28,
            },
            ZeroGapWhirRound {
                dom_base_log2: 20,
                coset_count: 64,
                base_rate_log2: 8,
                sqrt_r_ceil: 128,
                fold_k: 4,
                bchks_m: 5,
                fold_ts: vec![2_765_865, 1_955_762, 1_382_933, 977_881],
                shift_t: 2_765_865,
                ood_samples: 2,
                t_eff: 9_795_280,
                k_branches: 16,
                p_pow: 12,
                queries: 22,
            },
        ],
    };
    validate_zero_gap_spec(&spec).expect("built-in pq100-strict spec MUST clear 10-part Zero-Gap BCHKS25 firewall");
    spec
}

/// Certified 100-bit NIST `MAXDEPTH = 2^64` Zero-Gap Explicit `BCHKS25` Mixed-Field `Fp5+Fp6` (`K=1`, `256b`, `S <= 2^88`)!
/// Tuned for Step 4B 3-Bit SHA Bit-GKR + SC3-Fusion (`log_w = 18`, `~52.1 KB`, `~85 ms` single-core verify, full HVZK!).
pub fn strict_qrom_nist64_spec(log_w: u32) -> ZeroGapProtocolSpec {
    assert_eq!(log_w, 18, "strict_qrom_nist64_spec is tuned for full BIP-86 Bit-GKR log_w = 18");
    let spec = ZeroGapProtocolSpec {
        name: "nist64",
        work_bits: 100,
        depth_cap_bits: 64,
        c_num: 201,
        c_den: 100,
        log_w: 18,
        logup_denom: LOGUP_DENOM_BOUND,
        ext_gkr: 5,
        ext_pcs: 6,
        digest_bits: 256,
        qram_model: QramModel::NistMaxDepth64Qram(88),
        sc9_t: 99,
        sc5_t: 74,
        sc3_t: 57,
        sc2_gkr_t: 47,
        sc2_pcs_t: 1,
        logup_t: 8_656,
        batch_t: 1,
        final_vars: 8,
        rounds: vec![
            ZeroGapWhirRound {
                dom_base_log2: 23,
                coset_count: 64,
                base_rate_log2: 5,
                sqrt_r_ceil: 46,
                fold_k: 6,
                bchks_m: 4,
                fold_ts: vec![176_788, 125_008, 88_394, 62_504, 44_197, 31_252],
                shift_t: 0,
                ood_samples: 0,
                t_eff: 171_258,
                k_branches: 1,
                p_pow: 200,
                queries: 23,
            },
            ZeroGapWhirRound {
                dom_base_log2: 20,
                coset_count: 64,
                base_rate_log2: 8,
                sqrt_r_ceil: 128,
                fold_k: 4,
                bchks_m: 5,
                fold_ts: vec![487_027, 344_380, 243_514, 172_190],
                shift_t: 487_027,
                ood_samples: 2,
                t_eff: 1_336_891,
                k_branches: 1,
                p_pow: 200,
                queries: 17,
            },
        ],
    };
    validate_zero_gap_spec(&spec).expect("built-in nist64 spec MUST clear 10-part Zero-Gap BCHKS25 firewall");
    spec
}

/// Certified 100-bit NIST `MAXDEPTH = 2^64` Zero-Gap Explicit `BCHKS25` Mixed-Field `Fp5+Fp6` (`K=1`, `224b`, `S <= 2^56`)!
/// Direct match to `qrom-whir-sksfs::certZgNist64Sha224_1c` (`~56.7 KB`, ~90 ms single-core verify, full HVZK!).
pub fn strict_qrom_nist64_224_spec(log_w: u32) -> ZeroGapProtocolSpec {
    let mut spec = strict_qrom_nist64_spec(log_w);
    spec.name = "nist64-224";
    spec.digest_bits = 224;
    spec.qram_model = QramModel::NistMaxDepth64Qram(56);
    validate_zero_gap_spec(&spec).expect("built-in nist64-224 spec MUST clear 10-part Zero-Gap BCHKS25 firewall");
    spec
}

/// Exact integer binary search for smallest `t >= 1` satisfying `c_num * denom * 2^wd <= c_den * t^2 * p_ext`.
fn min_interactive_t_big(c_num: u64, c_den: u64, denom: u64, wd: u32, p_ext: &BigUint) -> u64 {
    let lhs = BigUint::from_u64(c_num).mul_u64(denom).shl(wd);
    let rhs_base = BigUint::from_u64(c_den).mul(p_ext);
    let mut lo = 1u64;
    let mut hi = 1u64 << 36;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if lhs.le(&rhs_base.mul_u64(mid).mul_u64(mid)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Exact integer binary search for smallest `t >= 1` satisfying `num48 * (c_num * kp) * 2^wd <= 48 * c_den * t^2 * p_pcs`.
fn min_fold_t_big(num48: &BigUint, c_num: u64, c_den: u64, kp: u64, wd: u32, p_pcs: &BigUint) -> u64 {
    let lhs = num48.mul_u64(c_num * kp).shl(wd);
    let rhs_base = p_pcs.mul_u64(48 * c_den);
    let mut lo = 1u64;
    let mut hi = 1u64 << 38;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if lhs.le(&rhs_base.mul_u64(mid).mul_u64(mid)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Exact integer binary search for smallest `t_eff >= 1` clearing the BCHKS25 Johnson-slack query bound!
fn min_query_teff_big(
    c_eff: u64,
    c_den: u64,
    bchks_m: u32,
    queries: usize,
    wd: u32,
    base_rate_log2: u32,
    coset_count: usize,
    p_pow: u64,
) -> Option<u64> {
    let e_l = 2 * wd;
    let e_r = base_rate_log2 * (queries as u32);
    let two_m1 = 2u64 * (bchks_m as u64) + 1;
    let two_m = 2u64 * (bchks_m as u64);
    let lhs_c = BigUint::from_u64(c_eff)
        .mul_u64(c_eff)
        .mul(&BigUint::pow_u64(two_m1, 2 * queries as u32));
    let rhs_base = BigUint::from_u64(c_den)
        .mul_u64(c_den)
        .mul(&BigUint::pow_u64(two_m, 2 * queries as u32))
        .mul_u64(p_pow)
        .mul_u64(p_pow)
        .mul(&BigUint::pow_u64(coset_count as u64, queries as u32));

    let check = |teff: u64| -> bool {
        let rhs_c = rhs_base.mul(&BigUint::pow_u64(teff, 4));
        if e_l <= e_r {
            lhs_c.le(&rhs_c.shl(e_r - e_l))
        } else {
            lhs_c.shl(e_l - e_r).le(&rhs_c)
        }
    };
    let max_t = 1u64 << 30;
    if !check(max_t) {
        return None;
    }
    let mut lo = 1u64;
    let mut hi = max_t;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if check(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// General deterministic 10-Part Zero-Gap Explicit `BCHKS25` Strict-QROM schedule synthesizer for ANY
/// `log_w ∈ 17..=22` and ANY `logup_denom >= 1`!
///
/// - For `log_w == 18 && logup_denom <= LOGUP_DENOM_BOUND`: returns the exact Step 4B certified schedules.
/// - For `log_w == 17` (reduced hardened lanes) or `log_w ∈ 19..=22` (multi-UTXO batches): searches a
///   deterministic 2/3-round grid, selects the minimum expected wire-size schedule under practical SKS-FS
///   and Merkle-leaf budgets, and asserts `validate_zero_gap_spec(&spec).is_ok()`!
pub fn strict_qrom_spec_for(
    profile_name: &str,
    log_w: u32,
    logup_denom: u64,
) -> ZeroGapProtocolSpec {
    let eff_denom = logup_denom.max(LOGUP_DENOM_BOUND);
    if log_w == 18 && eff_denom == LOGUP_DENOM_BOUND {
        return match profile_name {
            "pq100-strict" => strict_qrom_pq100_spec(18),
            "nist64" => strict_qrom_nist64_spec(18),
            "nist64-224" => strict_qrom_nist64_224_spec(18),
            _ => panic!("unknown strict QROM profile '{}'", profile_name),
        };
    }

    let (name, work_bits, depth_cap_bits, ext_gkr, ext_pcs, digest_bits, qram_model, k_branches, p_pow, max_teff) =
        match profile_name {
            "pq100-strict" => (
                "pq100-strict",
                100u32,
                100u32,
                6u32,
                7u32,
                256u32,
                QramModel::MemoryBounded56,
                16u32,
                12u64,
                16_000_000u64,
            ),
            "nist64" => (
                "nist64",
                100u32,
                64u32,
                5u32,
                6u32,
                256u32,
                QramModel::NistMaxDepth64Qram(88),
                1u32,
                200u64,
                2_000_000u64,
            ),
            "nist64-224" => (
                "nist64-224",
                100u32,
                64u32,
                5u32,
                6u32,
                224u32,
                QramModel::NistMaxDepth64Qram(56),
                1u32,
                200u64,
                2_000_000u64,
            ),
            _ => panic!("unknown strict QROM profile '{}'", profile_name),
        };

    let c_num = 201u64;
    let c_den = 100u64;
    let wd = work_bits + depth_cap_bits;
    let p_gkr = BigUint::pow_u64(KOALA_P_U64, ext_gkr);
    let p_pcs = BigUint::pow_u64(KOALA_P_U64, ext_pcs);
    let sc9_t = min_interactive_t_big(c_num, c_den, 9, wd, &p_gkr);
    let sc5_t = min_interactive_t_big(c_num, c_den, 5, wd, &p_gkr);
    let sc3_t = min_interactive_t_big(c_num, c_den, 3, wd, &p_gkr);
    let sc2_gkr_t = min_interactive_t_big(c_num, c_den, 2, wd, &p_gkr);
    let sc2_pcs_t = min_interactive_t_big(c_num, c_den, 2, wd, &p_pcs);
    let logup_t = min_interactive_t_big(c_num, c_den, eff_denom, wd, &p_gkr);
    let batch_t = min_interactive_t_big(c_num, c_den, (ext_gkr - 1).max(1) as u64, wd, &p_pcs);
    let kp: u64 = if depth_cap_bits < work_bits { k_branches as u64 } else { 1 };
    let digest_bytes = (digest_bits / 8) as usize;
    let max_k0 = if log_w == 17 { 7u32 } else { 8u32 };

    // Candidate (fold_ks, final_vars) skeletons tuned for each `log_w ∈ 17..=22`
    let mut skeletons: Vec<(Vec<u32>, u32)> = Vec::new();
    for k0 in 5u32..=max_k0 {
        // 2-round skeletons
        for k1 in 3u32..=6 {
            if k0 + k1 + 5 <= log_w && k0 + k1 + 8 >= log_w {
                skeletons.push((vec![k0, k1], log_w - k0 - k1));
            }
        }
        // 3-round skeletons (great for log_w = 19..=21!)
        if log_w >= 19 {
            for k1 in 3u32..=5 {
                for k2 in 3u32..=5 {
                    if k0 + k1 + k2 + 5 <= log_w && k0 + k1 + k2 + 8 >= log_w {
                        skeletons.push((vec![k0, k1, k2], log_w - k0 - k1 - k2));
                    }
                }
            }
        }
        // 4-round skeletons (ultra-compact + roomy HVZK for log_w = 21..=22!)
        if log_w >= 21 {
            for k1 in 3u32..=4 {
                for k2 in 3u32..=4 {
                    for k3 in 3u32..=4 {
                        if k0 + k1 + k2 + k3 + 5 <= log_w && k0 + k1 + k2 + k3 + 8 >= log_w {
                            skeletons.push((vec![k0, k1, k2, k3], log_w - k0 - k1 - k2 - k3));
                        }
                    }
                }
            }
        }
    }

    let mut best: Option<(usize, ZeroGapProtocolSpec)> = None;
    let coset_choices: &[usize] = if log_w >= 21 { &[64, 32, 127] } else { &[64, 32, 16] };
    let m_choices: &[u32] = &[4, 5, 6];

    for (fold_ks, final_vars) in skeletons {
        let n_rounds = fold_ks.len();
        let mut round_opts: Vec<Vec<(usize, ZeroGapWhirRound)>> = Vec::with_capacity(n_rounds);
        let mut cur_vars = log_w;
        let mut feasible = true;
        for r_idx in 0..n_rounds {
            let k = fold_ks[r_idx];
            let mut opts: Vec<(usize, ZeroGapWhirRound)> = Vec::new();
            let max_db = if r_idx == 0 {
                if log_w <= 17 { 22 } else if log_w == 18 { 23 } else { 24 }
            } else {
                (cur_vars + 9).min(23)
            };
            let min_db = if r_idx == 0 {
                (cur_vars + 2).min(max_db)
            } else {
                (cur_vars + 5).min(max_db)
            };
            for db in min_db..=max_db {
                let br = db - cur_vars;
                if db <= k || br < 2 {
                    continue;
                }
                let leaves_per_c = 1usize << (db - k);
                for &cc in coset_choices {
                    let total_leaves = cc * leaves_per_c;
                    if total_leaves > 16_777_216 {
                        continue; // Keep peak RAM & commit time snappy even at log_w = 22!
                    }
                    let inv_r = (cc as u64) << br;
                    let sqrt_r_ceil = isqrt_ceil_u64(inv_r);
                    let n0 = (cc as u64) << db;
                    let height = (total_leaves.next_power_of_two()).trailing_zeros();
                    for &m in m_choices {
                        let max_q = if r_idx == 0 {
                            (16384usize >> k).saturating_sub(8).min(48)
                        } else {
                            40
                        };
                        let mut found_q: Option<(usize, u64)> = None;
                        for q in 8..=max_q {
                            if let Some(te) = min_query_teff_big(
                                c_num * kp, c_den, m, q, wd, br, cc, p_pow,
                            ) {
                                if te <= max_teff {
                                    found_q = Some((q, te));
                                    break;
                                }
                            }
                        }
                        let Some((q, t_eff)) = found_q else { continue };
                        let mut fold_ts = Vec::with_capacity(k as usize);
                        let mut fold_too_big = false;
                        for step in 0..(k as usize) {
                            let nj = n0 >> step;
                            let num48 = bchks25_line_num48(nj, inv_r, sqrt_r_ceil, m);
                            let ft = min_fold_t_big(&num48, c_num, c_den, kp, wd, &p_pcs);
                            if ft > max_teff * 2 {
                                fold_too_big = true;
                                break;
                            }
                            fold_ts.push(ft);
                        }
                        if fold_too_big {
                            continue;
                        }
                        let shift_t = if r_idx == 0 { 0 } else { fold_ts[0] };
                        let ood_samples = if r_idx == 0 { 0 } else { 2 };
                        let coset_sz = 1usize << k;
                        let leaf_b = if r_idx == 0 {
                            (q * coset_sz * 31 + 7) / 8
                        } else {
                            (q * coset_sz * (ext_pcs as usize) * 31 + 7) / 8
                        };
                        let oct_exp = octopus_expected(height, q as u32).ceil() as usize;
                        let round_bytes = leaf_b + oct_exp * digest_bytes;
                        opts.push((
                            round_bytes,
                            ZeroGapWhirRound {
                                dom_base_log2: db,
                                coset_count: cc,
                                base_rate_log2: br,
                                sqrt_r_ceil,
                                fold_k: k,
                                bchks_m: m,
                                fold_ts,
                                shift_t,
                                ood_samples,
                                t_eff,
                                k_branches,
                                p_pow,
                                queries: q,
                            },
                        ));
                    }
                }
            }
            // Keep top-3 by smallest wire bytes PLUS top-2 by fewest queries (ensures HVZK f1_rows clearance!)
            opts.sort_by_key(|(b, r)| (*b, r.queries));
            let mut kept: Vec<(usize, ZeroGapWhirRound)> = opts.iter().take(3).cloned().collect();
            opts.sort_by_key(|(b, r)| (r.queries, *b));
            for cand in opts.into_iter().take(2) {
                if !kept.iter().any(|(_, k)| {
                    k.dom_base_log2 == cand.1.dom_base_log2
                        && k.coset_count == cand.1.coset_count
                        && k.bchks_m == cand.1.bchks_m
                }) {
                    kept.push(cand);
                }
            }
            if kept.is_empty() {
                feasible = false;
                break;
            }
            round_opts.push(kept);
            cur_vars -= k;
        }
        if !feasible {
            continue;
        }
        let final_poly_b = ((1usize << final_vars) * (ext_pcs as usize) * 31 + 7) / 8;
        let try_combo = |rounds_vec: Vec<ZeroGapWhirRound>, est_b: usize, best: &mut Option<(usize, ZeroGapProtocolSpec)>| {
            let spec = ZeroGapProtocolSpec {
                name,
                work_bits,
                depth_cap_bits,
                c_num,
                c_den,
                log_w,
                logup_denom: eff_denom,
                ext_gkr,
                ext_pcs,
                digest_bits,
                qram_model,
                sc9_t,
                sc5_t,
                sc3_t,
                sc2_gkr_t,
                sc2_pcs_t,
                logup_t,
                batch_t,
                final_vars,
                rounds: rounds_vec,
            };
            if validate_zero_gap_spec(&spec).is_ok() {
                let better = match best {
                    None => true,
                    Some((bb, _)) => est_b < *bb,
                };
                if better {
                    *best = Some((est_b, spec));
                }
            }
        };

        if n_rounds == 2 {
            for (b0, r0) in &round_opts[0] {
                for (b1, r1) in &round_opts[1] {
                    try_combo(vec![r0.clone(), r1.clone()], b0 + b1 + final_poly_b, &mut best);
                }
            }
        } else if n_rounds == 3 {
            for (b0, r0) in &round_opts[0] {
                for (b1, r1) in &round_opts[1] {
                    for (b2, r2) in &round_opts[2] {
                        try_combo(
                            vec![r0.clone(), r1.clone(), r2.clone()],
                            b0 + b1 + b2 + final_poly_b,
                            &mut best,
                        );
                    }
                }
            }
        } else if n_rounds == 4 {
            for (b0, r0) in &round_opts[0] {
                for (b1, r1) in &round_opts[1] {
                    for (b2, r2) in &round_opts[2] {
                        for (b3, r3) in &round_opts[3] {
                            try_combo(
                                vec![r0.clone(), r1.clone(), r2.clone(), r3.clone()],
                                b0 + b1 + b2 + b3 + final_poly_b,
                                &mut best,
                            );
                        }
                    }
                }
            }
        }
    }

    best.unwrap_or_else(|| {
        panic!(
            "failed to synthesize Zero-Gap strict QROM spec for profile='{}' log_w={} logup_denom={}",
            profile_name, log_w, eff_denom
        )
    })
    .1
}

/// Emit `Bip32PqLean/GeneratedCert.lean` with BOTH legacy `WhirRoundSpec` certificates AND
/// 10-part Zero-Gap Explicit `BCHKS25` `ZeroGapProtocolSpec` certificates!
pub fn render_lean_cert_full(
    named_cands: &[(&str, &WhirCandidate)],
    zero_gap_specs: &[(&str, &ZeroGapProtocolSpec)],
) -> String {
    let mut out = String::new();
    out.push_str("import Bip32PqLean.WhirSoundness\n");
    if !zero_gap_specs.is_empty() {
        out.push_str("import Bip32PqLean.ZeroGapQrom\n");
    }
    out.push_str("\n/-!\n# Auto-Generated Lean 4 Frontier & Strict-QROM Zero-Gap Soundness Certificates\n");
    out.push_str("Emitted automatically by `bip32-pq-opt --emit-lean`. Do not hand-edit.\n-/\n\n");
    out.push_str("namespace Bip32PqLean.GeneratedCert\n\n");
    out.push_str("open Bip32PqLean.WhirSoundness\n");
    if !zero_gap_specs.is_empty() {
        out.push_str("open Bip32PqLean.ZeroGapQrom\n");
    }
    out.push('\n');

    for &(ident, c) in named_cands {
        let regime_str = match c.regime {
            Regime::JohnsonBound => ".johnsonBound",
            Regime::CapacityBound => ".capacityBound",
        };
        let model_str = match c.model {
            SecurityModel::ClassicalROM => ".classicalROM",
            SecurityModel::QuantumQROM => ".quantumQROM",
        };
        let eff_target = c.target_bits + round_soundness_margin(c.rounds.len(), c.regime);
        out.push_str(&format!(
            "/-- `{}` | {} | {} B exp / {} B worst | ~{:.1} ms est prover (eff_target={}b) -/\n",
            ident, c.name, c.total_bytes_expected, c.total_bytes_worst, c.est_prover_ms, eff_target
        ));
        out.push_str(&format!("def {} : List WhirRoundSpec :=\n", ident));
        for (i, r) in c.rounds.iter().enumerate() {
            let prefix = if i == 0 { "  [ " } else { "  , " };
            out.push_str(&format!(
                "{}{{ invRate := 2 ^ {}, queries := {}, powBits := {}, targetBits := {} }}\n",
                prefix, r.inv_rate_log2, r.queries, r.pow_bits, eff_target
            ));
        }
        out.push_str("  ]\n\n");
        out.push_str(&format!(
            "theorem {}_sound :\n    scheduleSound {} {} {} := by\n  unfold {}\n",
            ident, regime_str, model_str, ident, ident
        ));
        for _ in &c.rounds {
            out.push_str("  refine scheduleSound_cons (by decide) ?_\n");
        }
        out.push_str("  exact scheduleSound_nil _ _\n\n");
    }

    for &(ident, s) in zero_gap_specs {
        let qm_str = match s.qram_model {
            QramModel::UnlimitedQramUnboundedDepth => ".unlimitedQramUnboundedDepth".to_string(),
            QramModel::MemoryBounded56 => ".memoryBounded56".to_string(),
            QramModel::NistMaxDepth64UnlimitedQram => ".nistMaxDepth64UnlimitedQram".to_string(),
            QramModel::NistMaxDepth64Qram(sb) => format!(".nistMaxDepth64Qram {}", sb),
        };
        out.push_str(&format!(
            "/-- `{}` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 ({}) | Mixed F_{{p^{}}}+F_{{p^{}}} | {}b digest -/\n",
            ident, s.name, s.ext_gkr, s.ext_pcs, s.digest_bits
        ));
        out.push_str(&format!("def {} : ZeroGapProtocolSpec :=\n", ident));
        out.push_str(&format!(
            "  {{ workBits := {}, depthCapBits := {}, cNum := {}, cDen := {}, logW := {}, logupDenom := {}\n",
            s.work_bits, s.depth_cap_bits, s.c_num, s.c_den, s.log_w, s.logup_denom
        ));
        out.push_str(&format!(
            "  , extGkr := {}, extPcs := {}, digestBits := {}, qramModel := {}\n",
            s.ext_gkr, s.ext_pcs, s.digest_bits, qm_str
        ));
        out.push_str(&format!(
            "  , sc9T := {}, sc5T := {}, sc3T := {}, sc2GkrT := {}, sc2PcsT := {}, logupT := {}, batchT := {}, finalVars := {}\n",
            s.sc9_t, s.sc5_t, s.sc3_t, s.sc2_gkr_t, s.sc2_pcs_t, s.logup_t, s.batch_t, s.final_vars
        ));
        out.push_str("  , rounds :=\n");
        for (i, r) in s.rounds.iter().enumerate() {
            let prefix = if i == 0 { "      [ " } else { "      , " };
            let fts: Vec<String> = r.fold_ts.iter().map(|t| t.to_string()).collect();
            out.push_str(&format!(
                "{}{{ domBaseLog2 := {}, cosetCount := {}, baseRateLog2 := {}, sqrtRCeil := {}, foldK := {}, bchksM := {}, foldTs := [{}], shiftT := {}, oodSamples := {}, tEff := {}, kBranches := {}, pPow := {}, queries := {} }}\n",
                prefix,
                r.dom_base_log2,
                r.coset_count,
                r.base_rate_log2,
                r.sqrt_r_ceil,
                r.fold_k,
                r.bchks_m,
                fts.join(", "),
                r.shift_t,
                r.ood_samples,
                r.t_eff,
                r.k_branches,
                r.p_pow,
                r.queries
            ));
        }
        out.push_str("      ]\n  }\n\n");
        out.push_str(&format!(
            "theorem {}_zerogap_sound :\n    zeroGapProtocolSound {} := by\n  exact zeroGapProtocolSound_of_check {} (by decide)\n\n",
            ident, ident, ident
        ));
    }

    out.push_str("end Bip32PqLean.GeneratedCert\n");
    out
}
