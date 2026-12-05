//! 18-Core Hardware-Calibrated Exact-Wire WHIR + Octopus Merged Merkle Pareto Optimizer
//! with Asymmetric Per-Round PoW Grinding & Automatic Lean 4 + Real-Prover Config Export!
//!
//! Directly models the EXACT binary serialization of `whir_pcs.rs`:
//! - Tight 31-bit / 124-bit KoalaBear field packing
//! - Degree-2 compressed sumcheck `(g(0), g(2))`
//! - Final small polynomial in the clear (`2^m_final` Fp4 elems, `m_final ∈ 4..=7`)
//! - 1-to-4 WHIR rounds with `k ∈ 2..=7`, `inv_rate ∈ 2^2..2^12`, asymmetric per-round PoW!

use crate::whir_pcs::WhirConfig;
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
    pub leaf_bytes: usize,
    pub merkle_height: u32,
    pub octopus_nodes_worst: usize,
    pub octopus_nodes_expected: f64,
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
    pub total_merkle_bytes_expected: usize,
    pub total_leaf_bytes: usize,
    pub meta_bytes: usize,
    pub verifier_hashes: usize,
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

/// Minimum integer query count `q` satisfying the EXACT Lean 4 soundness inequality:
/// - Capacity: `2^req <= (2^r)^q`  <=>  `req <= r * q`
/// - Johnson:  `2^(2*req) <= (2^r)^q` <=> `2 * req <= r * q`
#[inline]
pub fn min_queries_exact(
    regime: Regime,
    model: SecurityModel,
    inv_rate_log2: u32,
    pow_bits: u32,
    target_bits: u32,
) -> u32 {
    let eff_pow = match model {
        SecurityModel::ClassicalROM => pow_bits,
        SecurityModel::QuantumQROM => pow_bits / 2,
    };
    let req = target_bits.saturating_sub(eff_pow);
    if req == 0 {
        return 1;
    }
    let num = match regime {
        Regime::CapacityBound => req,
        Regime::JohnsonBound => 2 * req,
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
fn packed_fp4_bytes(count: usize) -> usize {
    (count * 4 * 31 + 7) / 8
}

/// Evaluate one exact WHIR wire schedule matching `whir_pcs.rs` byte-for-byte!
/// When `batch2_delta = Some(delta)`, evaluates exact Batched 2-Polynomial WHIR wire size
/// (Round 0 opens BOTH `tree_a` (2^{k0} leaves) and `tree_b` (2^{k0-delta} leaves); Round 1+ is shared 1x!).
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
    batch2_delta: Option<u32>,
) -> Option<WhirCandidate> {
    let n_rounds = fold_ks.len();
    if let Some(delta) = batch2_delta {
        if fold_ks[0] <= delta {
            return None; // need k_b = k0 - delta >= 1!
        }
    }
    let total_folded: u32 = fold_ks.iter().sum();
    if total_folded >= num_vars {
        return None;
    }
    let final_vars = num_vars - total_folded;
    let min_final_vars = if num_vars >= 18 { 6 } else { 3 };
    if final_vars < min_final_vars || final_vars > 8 {
        return None;
    }

    let mut cur_vars = num_vars;
    let mut rounds: Vec<WhirRound> = Vec::with_capacity(n_rounds);
    let mut total_merkle_worst = 0usize;
    let mut total_merkle_exp = 0.0f64;
    let mut total_leaf_bytes = 0usize;
    let mut meta_bytes = if batch2_delta.is_some() { packed_fp4_bytes(2) } else { 0 };
    let mut verifier_hashes = 0usize;
    let mut prover_hash_ops = 0.0f64;
    let mut pow_hash_ops = 0.0f64;
    let mut ntt_ops = 0.0f64;

    for r in 0..n_rounds {
        let k = fold_ks[r];
        let inv_r_log2 = inv_rate_log2s[r];
        let domain_log2 = cur_vars + inv_r_log2;
        if domain_log2 > 27 || domain_log2 <= k {
            return None; // Multi-coset KoalaBear up to 2^27 (8 disjoint cosets of H_24)!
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
            let b_extra = match batch2_delta {
                Some(delta) => packed_fp_bytes((queries as usize) * (1usize << (k - delta))),
                None => 0,
            };
            packed_fp_bytes((queries as usize) * coset_sz) + b_extra
        } else {
            packed_fp4_bytes((queries as usize) * coset_sz)
        };
        let oct_worst = octopus_worst_case(merkle_height, queries);
        let oct_exp = octopus_expected(merkle_height, queries);
        let tree_mult = if r == 0 && batch2_delta.is_some() { 2 } else { 1 };

        // Sumcheck bytes for this round: k pairs (g0, g2) = 2*k Fp4 elems
        meta_bytes += packed_fp4_bytes((k as usize) * 2);
        // Root + OOD for intermediate rounds r >= 1
        if r >= 1 {
            meta_bytes += digest_bytes + packed_fp4_bytes(ood_samples);
        }
        // PoW nonce (8B) + sibling len prefix (4B * tree_mult)
        meta_bytes += 8 + 4 * tree_mult;

        total_merkle_worst += tree_mult * oct_worst * digest_bytes;
        total_merkle_exp += (tree_mult as f64) * oct_exp * (digest_bytes as f64);
        total_leaf_bytes += leaf_bytes;
        verifier_hashes += tree_mult * (oct_worst + (queries as usize));

        let single_leaf_bytes = if r == 0 {
            packed_fp_bytes(coset_sz)
        } else {
            packed_fp4_bytes(coset_sz)
        };
        let num_leaves = (1u64 << merkle_height) as f64;
        prover_hash_ops += num_leaves * (1.0 + ((single_leaf_bytes + 64) / 64) as f64);
        if r == 0 {
            if let Some(delta) = batch2_delta {
                let b_leaf = packed_fp_bytes(1usize << (k - delta));
                prover_hash_ops += num_leaves * (1.0 + ((b_leaf + 64) / 64) as f64);
            }
        }
        pow_hash_ops += 2.0f64.powi(pow_bits[r] as i32);
        let dom_sz = (1u64 << domain_log2) as f64;
        ntt_ops += dom_sz * (domain_log2 as f64) * if r == 0 { 1.0 } else { 4.0 };
        if r == 0 {
            if let Some(delta) = batch2_delta {
                let dom_b = (1u64 << (domain_log2 - delta)) as f64;
                ntt_ops += dom_b * ((domain_log2 - delta) as f64);
            }
        }

        rounds.push(WhirRound {
            domain_log2,
            inv_rate: 1u32 << inv_r_log2,
            inv_rate_log2: inv_r_log2,
            fold_k: k,
            queries,
            pow_bits: pow_bits[r],
            leaf_bytes,
            merkle_height,
            octopus_nodes_worst: oct_worst,
            octopus_nodes_expected: oct_exp,
        });

        cur_vars -= k;
    }

    let final_poly_bytes = packed_fp4_bytes(1usize << final_vars);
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
        total_merkle_bytes_expected: total_merkle_exp.ceil() as usize,
        total_leaf_bytes,
        meta_bytes,
        verifier_hashes,
        est_prover_ms,
    })
}

/// Multi-core parallel sweep across `R ∈ {2, 3}` WHIR rounds, `k ∈ {2..7}`, `r ∈ {3..12}`,
/// and **asymmetric per-round PoW grinding** (`pow ∈ {18, 20, 22, 24, 26, 28}`)!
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
    optimize_whir_internal(
        num_vars, regime, model, target_bits, digest_bytes, hw_sha256_mhps, max_prover_ms, None,
    )
}

/// 18-core exact-wire optimizer for **Batched 2-Polynomial WHIR** (`poly_a` of `2^num_vars` + `poly_b` of `2^(num_vars - delta)`)!
pub fn optimize_whir_batch2_exact_wire(
    num_vars: u32,
    delta: u32,
    regime: Regime,
    model: SecurityModel,
    target_bits: u32,
    digest_bytes: usize,
    hw_sha256_mhps: f64,
    max_prover_ms: f64,
) -> (WhirCandidate, usize) {
    optimize_whir_internal(
        num_vars, regime, model, target_bits, digest_bytes, hw_sha256_mhps, max_prover_ms, Some(delta),
    )
}

fn optimize_whir_internal(
    num_vars: u32,
    regime: Regime,
    model: SecurityModel,
    target_bits: u32,
    digest_bytes: usize,
    hw_sha256_mhps: f64,
    max_prover_ms: f64,
    batch2_delta: Option<u32>,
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
                                    ks, rs, &[p0, p1], hw_sha256_mhps, max_prover_ms, batch2_delta,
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
                                        ks, rs, &[p0, p1, p2], hw_sha256_mhps, max_prover_ms, batch2_delta,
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
                ks, rs, &pows, hw_sha256_mhps, f64::INFINITY, batch2_delta,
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

/// Automatically emit `Bip32PqLean/GeneratedCert.lean` certifying ALL rounds (with O(1) Lean kernel proofs!).
pub fn render_lean_cert(named_cands: &[(&str, &WhirCandidate)]) -> String {
    let mut out = String::new();
    out.push_str("import Bip32PqLean.WhirSoundness\n\n");
    out.push_str("/-!\n# Auto-Generated Lean 4 Frontier Soundness Certificates\n");
    out.push_str("Emitted automatically by `bip32-pq-opt --emit-lean`. Do not hand-edit.\n-/\n\n");
    out.push_str("namespace Bip32PqLean.GeneratedCert\n\n");
    out.push_str("open Bip32PqLean.WhirSoundness\n\n");

    for &(ident, c) in named_cands {
        let regime_str = match c.regime {
            Regime::JohnsonBound => ".johnsonBound",
            Regime::CapacityBound => ".capacityBound",
        };
        let model_str = match c.model {
            SecurityModel::ClassicalROM => ".classicalROM",
            SecurityModel::QuantumQROM => ".quantumQROM",
        };
        out.push_str(&format!(
            "/-- `{}` | {} | {} B exp / {} B worst | ~{:.1} ms est prover -/\n",
            ident, c.name, c.total_bytes_expected, c.total_bytes_worst, c.est_prover_ms
        ));
        let eff_target = c.target_bits + round_soundness_margin(c.rounds.len(), c.regime);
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

    out.push_str("end Bip32PqLean.GeneratedCert\n");
    out
}
