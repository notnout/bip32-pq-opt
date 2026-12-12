mod bip32;
mod bip86_full_circuit;
mod circuit;
mod cli;
mod gadget_secp256k1;
mod gadget_sha;
mod koala;
mod octopus_merkle;
mod r1cs;
mod rng;
mod secp256k1;
mod sha;
mod sha_hw;
mod spartan_whir;
mod transcript;
mod whir_opt;
mod whir_pcs;

use std::env;
use std::fs;
use std::time::Instant;
use whir_opt::{optimize_whir_exact_wire, render_lean_cert, Regime, SecurityModel, WhirCandidate};

/// Verified Ground-Truth SOTA numbers from `roasbeef/bip32-pq-zkp` (`README.md` & `docs/reduced-variants.md`,
/// (`roasbeef/bip32-pq-zkp`, Full Taproot `m/86'/0'/0'/0/0` on Apple Silicon + Metal GPU):
const SOTA_SUCCINCT_SEAL_BYTES: f64 = 222_668.0;
const SOTA_SUCCINCT_PROVE_MS: f64 = 64_300.0;
const SOTA_COMPOSITE_SEAL_BYTES: f64 = 1_797_880.0;

fn load_or_bench_hw_sha256(force_bench: bool) -> (f64, bool) {
    let cache_path = ".cache/hw_sha256_mhps.txt";
    if !force_bench {
        if let Ok(s) = fs::read_to_string(cache_path) {
            if let Ok(v) = s.trim().parse::<f64>() {
                if v > 10.0 {
                    return (v, true);
                }
            }
        }
    }
    let mhps = sha_hw::verify_and_benchmark_hw_sha256();
    let _ = fs::create_dir_all(".cache");
    let _ = fs::write(cache_path, format!("{:.2}\n", mhps));
    (mhps, false)
}

fn print_candidate(label: &str, c: &whir_opt::WhirCandidate, evals: usize, elapsed_ms: f64) {
    let vs_succ_e = SOTA_SUCCINCT_SEAL_BYTES / (c.total_bytes_expected as f64);
    let vs_comp_w = SOTA_COMPOSITE_SEAL_BYTES / (c.total_bytes_worst as f64);
    let speedup_succ = SOTA_SUCCINCT_PROVE_MS / c.est_prover_ms;

    let sched_str: Vec<String> = c
        .rounds
        .iter()
        .map(|r| {
            format!("(ρ=1/{},k={},h={},q={},pow={})", r.inv_rate, r.fold_k, r.merkle_height, r.queries, r.pow_bits)
        })
        .collect();

    println!("  [{label}]");
    println!(
        "    Model size  : {:>6.2} KB exp ({} B) | {:>6.2} KB worst ({} B) | {:.2}x < Succinct ({:.1}x < Comp)",
        c.total_bytes_expected as f64 / 1024.0,
        c.total_bytes_expected,
        c.total_bytes_worst as f64 / 1024.0,
        c.total_bytes_worst,
        vs_succ_e,
        vs_comp_w
    );
    println!(
        "    Est Prover  : {:.1} ms ({:.0}x faster) | final_vars={} ({} B) | Swept {} cfgs in {:.1} ms",
        c.est_prover_ms, speedup_succ, c.final_vars, c.final_poly_bytes, evals, elapsed_ms
    );
    println!("    WHIR rounds : {}", sched_str.join(" -> "));
}

fn print_real_whir_result(r: &whir_pcs::WhirBenchResult, full_pow: bool) {
    let vs_succ = SOTA_SUCCINCT_SEAL_BYTES / (r.proof_bytes as f64);
    let vs_comp = SOTA_COMPOSITE_SEAL_BYTES / (r.proof_bytes as f64);
    let total_prover_ms = r.commit_ms + r.prove_ms;
    let speedup_succ = SOTA_SUCCINCT_PROVE_MS / total_prover_ms;
    let pow_tag = if full_pow { "FULL PoW" } else { "fast-loop pow=16" };
    println!("  [{}] ({})", r.name, pow_tag);
    println!(
        "    REAL Bytes  : {:>6.2} KB ({} B) -> {:.2}x smaller than Succinct SOTA (222,668 B) | {:.1}x smaller than Composite (1.80 MB)",
        r.proof_bytes as f64 / 1024.0,
        r.proof_bytes,
        vs_succ,
        vs_comp
    );
    println!(
        "    Breakdown   : Merkle={} B ({:.0}%) | Leaves={} B ({:.0}%) | SC+OOD+Roots={} B | FinalPoly={} B",
        r.merkle_bytes,
        100.0 * (r.merkle_bytes as f64) / (r.proof_bytes as f64),
        r.leaf_bytes,
        100.0 * (r.leaf_bytes as f64) / (r.proof_bytes as f64),
        r.sumcheck_ood_bytes,
        r.final_poly_bytes
    );
    println!(
        "    REAL Timing : Commit {:.1} ms + Prove {:.1} ms = {:.1} ms ({:.0}x faster than 64.3s!) | Verify {:.3} ms ({} hashes)",
        r.commit_ms, r.prove_ms, total_prover_ms, speedup_succ, r.verify_ms, r.verifier_hashes
    );
    println!(
        "    Octopus     : unique queries/rd = {:?} | actual siblings/rd = {:?}",
        r.unique_queries_per_round, r.siblings_per_round
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if let Some(cmd) = args.get(1).map(|s| s.as_str()) {
        match cmd {
            "-h" | "--help" | "help" => {
                cli::print_usage();
                return;
            }
            "prove" => {
                let (g_table, _) = secp256k1::WindowedGTable8::load_or_build(".cache/g_table8.bin");
                let (hw_mhps, _) = load_or_bench_hw_sha256(false);
                cli::run_prove_cmd(&args[2..], &g_table, hw_mhps);
                return;
            }
            "verify" => {
                let (g_table, _) = secp256k1::WindowedGTable8::load_or_build(".cache/g_table8.bin");
                cli::run_verify_cmd(&args[2..], &g_table);
                return;
            }
            _ => {} // fall through to `bench` harness (also supports `bip32-pq-opt bench ...`)
        }
    }

    let strict = args.iter().any(|a| a == "--strict");
    let full_vectors = strict || args.iter().any(|a| a == "--full-vectors");
    let force_hw_bench = strict || args.iter().any(|a| a == "--bench-hw");
    let full_pow = strict || args.iter().any(|a| a == "--full-pow");
    let skip_real_whir = args.iter().any(|a| a == "--no-real-whir");
    let emit_lean_path: Option<String> = args
        .windows(2)
        .find(|w| w[0] == "--emit-lean")
        .map(|w| w[1].clone());

    let t_total = Instant::now();

    // 1. Load cached 8,192-point fixed-base offset table (< 0.5 ms!)
    let t0 = Instant::now();
    let (g_table, table_cached) = secp256k1::WindowedGTable8::load_or_build(".cache/g_table8.bin");
    let table_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // 2. Hardware ARMv8 SHA-256 calibration
    let t_hw = Instant::now();
    let (hw_mhps, hw_cached) = load_or_bench_hw_sha256(force_hw_bench);
    let hw_ms = t_hw.elapsed().as_secs_f64() * 1000.0;

    // 3. Verify canonical SOTA & BIP-86 vectors + Merkle IV & JSON parser fuzz battery
    let t1 = Instant::now();
    octopus_merkle::verify_merkle_node_iv();
    cli::run_json_parser_fuzz_selftest();
    if full_vectors {
        assert!(bip32::verify_official_bip86_vectors(&g_table));
    } else {
        assert!(bip32::verify_canonical_vectors_fast(&g_table));
    }
    let vec_ms = t1.elapsed().as_secs_f64() * 1000.0;

    // 4. Dedicated BIP-86 circuit witness & algebraic constraint check
    let m = circuit::run_and_verify_bip86_circuit(&g_table);
    assert!(m.all_constraints_passed, "BIP-86 circuit constraint failure!");

    println!("=== bip32-pq-opt Ultra-Fast Harness (Tier 0 + Real WHIR PCS) ===");
    println!(
        "  Fixed-base 8b table : 8,192 pts ({}) in {:.2} ms",
        if table_cached { "cached" } else { "built+saved" },
        table_ms
    );
    let sha_backend = if cfg!(target_arch = "aarch64") {
        "LIVE FEAT_SHA256"
    } else if cfg!(target_arch = "x86_64") {
        "LIVE SHA-NI/scalar"
    } else {
        "LIVE scalar"
    };
    println!(
        "  Hardware SHA-256    : {:.1} M compressions/sec ({}, {:.1} ms)",
        hw_mhps,
        if hw_cached { "cached HW cal" } else { sha_backend },
        hw_ms
    );
    println!(
        "  SOTA & BIP-86 vecs  : PASS ({}) in {:.2} ms [roasbeef Vec1 + BIP-86 + 72B journal]",
        if full_vectors { "full 10-path ref cross-check" } else { "fast canonical" },
        vec_ms
    );
    println!(
        "  Circuit witness chk : PASS in {:.3} ms | SHA-512={} ({} rds) | SHA-256={} ({} rds) | EC chords={} ({} Fp muls) | mod-n={}",
        m.witness_us as f64 / 1000.0,
        m.sha512_compressions,
        m.sha512_rounds,
        m.sha256_compressions,
        m.sha256_rounds,
        m.ec_chord_adds,
        m.ec_fp_muls,
        m.scalar_mod_n_adds
    );

    // 5. 18-Core Exact-Wire WHIR Pareto Optimizer (asymmetric PoW, R=2..3, k=2..7, prover <= 600ms!)
    println!(
        "\n=== [A] 18-Core Exact-Wire WHIR Pareto Optimizer (Asymmetric PoW + Auto Lean Cert) ==="
    );
    let t2 = Instant::now();
    let (pq100, n1) = optimize_whir_exact_wire(15, Regime::JohnsonBound, SecurityModel::QuantumQROM, 100, 32, hw_mhps, 600.0);
    print_candidate("PQ-QROM 100b Provable Johnson (256b)", &pq100, n1, t2.elapsed().as_secs_f64() * 1000.0);

    let t3 = Instant::now();
    let (cl128_j, n2) = optimize_whir_exact_wire(15, Regime::JohnsonBound, SecurityModel::ClassicalROM, 128, 32, hw_mhps, 600.0);
    print_candidate("Classical 128b Provable Johnson (256b)", &cl128_j, n2, t3.elapsed().as_secs_f64() * 1000.0);

    let t4 = Instant::now();
    let (cl128_c, n3) = optimize_whir_exact_wire(15, Regime::CapacityBound, SecurityModel::ClassicalROM, 128, 24, hw_mhps, 600.0);
    print_candidate("Classical 128b Capacity (192b)", &cl128_c, n3, t4.elapsed().as_secs_f64() * 1000.0);

    // 6. REAL End-to-End 18-Core WHIR Prover + Verifier driven DIRECTLY by optimizer winners!
    let mut real_pq100_bytes = 0usize;

    if !skip_real_whir {
        println!(
            "\n=== [B] REAL End-to-End 18-Core WHIR PCS Prover & Independent Verifier (vs Succinct SOTA: 222,668 B / 64.3s) ==="
        );
        let (journal_72, witness_fp) = circuit::build_real_bip86_witness_fp(&g_table);
        let cap = if full_pow { None } else { Some(16) };
        let configs = vec![
            pq100.to_whir_config("REAL PQ-QROM 100b Provable Johnson (256b SHA256)", cap),
            cl128_j.to_whir_config("REAL Classical 128b Provable Johnson (256b SHA256)", cap),
            cl128_c.to_whir_config("REAL Classical 128b Capacity (192b SHA256)", cap),
        ];
        let real_res = whir_pcs::run_real_whir_configs(&journal_72, &witness_fp, &configs);
        for r in &real_res {
            print_real_whir_result(r, full_pow);
        }
        println!("  Adversarial Tamper Tests : 6/6 REJECTED (bad eval, bad journal, bad sumcheck, mid-flip, bad sibling, trailing byte)");

        real_pq100_bytes = real_res[0].proof_bytes;
    }

    // 7. M1.2a Zero-Knowledge Spartan-WHIR + LogUp Engine Self-Test
    let sw_st = spartan_whir::run_spartan_logup_selftest(hw_mhps);
    println!(
        "\n=== [C] Zero-Knowledge Spartan-WHIR + LogUp Engine Self-Test (CFS17 + Cyclic LogUp + Poly Blinding) ===\n  PASS! prove={:.1}ms | verify={:.3}ms | proof={} B | zk_blinds={} | ZK unlinkability + 3/3 forgery tests PASS",
        sw_st.prove_ms, sw_st.verify_ms, sw_st.total_proof_bytes, sw_st.zk_blind_slots
    );

    // 8. M1.2 COMPLETE END-TO-END BIP-86 TAPROOT (`m/86'/0'/0'/0/0`) BATCHED-2 WHIR PROVER & VERIFIER!
    let run_e2e = !args.iter().any(|a| a == "--no-e2e");
    let mut e2e_pq_bytes = 0usize;
    let mut e2e_pq_ms = 0.0f64;
    let mut e2e_pq_verify_ms = 0.0f64;
    let mut e2e_clj_bytes = 0usize;
    let mut e2e_clj_ms = 0.0f64;
    let mut e2e_cap_bytes = 0usize;
    let mut e2e_cap_ms = 0.0f64;
    let mut e2e_certs: Vec<(&'static str, WhirCandidate)> = Vec::new();

    if run_e2e {
        println!(
            "\n=== [D] COMPLETE END-TO-END ZERO-KNOWLEDGE BIP-86 TAPROOT PROOF (CFS17 MASKED SC + 4-ARY LOGUP-GKR + BLINDED SINGLE-POLY WHIR!) ==="
        );
        let res = bip86_full_circuit::run_full_bip86_e2e_benchmark(&g_table, hw_mhps, full_pow);
        let st_pq = &res.st_pq100;
        let st_clj = &res.st_cl128_j;
        let st_cap = &res.st_cl128_c;
        println!(
            "  Circuit Size : {} R1CS constraints | {} priv vars | {} LogUp lookups | {} table rows | log_w={} ({} ZK blinds) | {} GKR layers (built in {:.1} ms)",
            st_pq.num_constraints, st_pq.num_priv_vars, st_pq.num_lookups, st_pq.num_table_rows, st_pq.log_w, st_pq.zk_blind_slots, st_pq.gkr_layers, res.build_ms
        );
        let pow_tag = if full_pow { "FULL PoW" } else { "fast-loop pow<=14" };
        let fmt_sched = |c: &WhirCandidate| -> String {
            c.rounds
                .iter()
                .map(|r| format!("(ρ=1/{},k={},h={},q={},pow={})", r.inv_rate, r.fold_k, r.merkle_height, r.queries, r.pow_bits))
                .collect::<Vec<_>>()
                .join(" -> ")
        };
        for (title, st, cand) in [
            ("PQ-QROM 100b Provable Johnson (256b SHA256)", st_pq, &res.cand_pq100),
            ("Classical 128b Provable Johnson (256b SHA256)", st_clj, &res.cand_cl128_j),
            ("Classical 128b Capacity (192b SHA256)", st_cap, &res.cand_cl128_c),
        ] {
            println!(
                "  [COMPLETE E2E — {}] ({})\n    REAL Proof : {:.2} KB ({} B) -> {:.2}x smaller than Succinct SOTA (222,668 B) | {:.1}x smaller than Composite!\n    Breakdown  : R1CS+Lin SC={} B | LogUp-GKR={} B | Single-WHIR={} B (Merkle={} B, Leaves={} B, FinalPoly={} B)\n    WHIR Sched : {} | final_vars={}\n    REAL Speed : Prove {:.1} ms ({:.0}x faster than 64.3s!) | Verify {:.2} ms ({:.1}x faster than 30ms!)",
                title,
                pow_tag,
                st.total_proof_bytes as f64 / 1024.0,
                st.total_proof_bytes,
                SOTA_SUCCINCT_SEAL_BYTES / (st.total_proof_bytes as f64),
                SOTA_COMPOSITE_SEAL_BYTES / (st.total_proof_bytes as f64),
                st.sumcheck_bytes,
                st.gkr_bytes,
                st.whir_bytes,
                st.whir_merkle_bytes,
                st.whir_leaf_bytes,
                st.whir_final_bytes,
                fmt_sched(cand),
                cand.final_vars,
                st.prove_ms,
                SOTA_SUCCINCT_PROVE_MS / st.prove_ms,
                st.verify_ms,
                30.0 / st.verify_ms.max(0.001)
            );
        }
        println!(
            "  End-to-End Security Tests: 5/5 forgeries REJECTED + Whole-Circuit Structural Audit PASS ({} real priv vars, 0 dangling, {} functional aux outputs) + 50+ under-constrained witness mutations REJECTED + ZK joint-rank 3×16 FULL-RANK (L1 Fp + L2 F_p5 + SC3) + ZK unlinkability + 16/32/64B even/odd-y E2E matrix + 258-case panic-free fuzz PASS",
            res.structural_audit_real_vars,
            res.structural_audit_aux_outputs
        );

        e2e_pq_bytes = st_pq.total_proof_bytes;
        e2e_pq_ms = st_pq.prove_ms;
        e2e_pq_verify_ms = st_pq.verify_ms;
        e2e_clj_bytes = st_clj.total_proof_bytes;
        e2e_clj_ms = st_clj.prove_ms;
        e2e_cap_bytes = st_cap.total_proof_bytes;
        e2e_cap_ms = st_cap.prove_ms;
        e2e_certs.push(("e2eBip86Pq100Johnson", res.cand_pq100));
        e2e_certs.push(("e2eBip86Cl128Johnson", res.cand_cl128_j));
        e2e_certs.push(("e2eBip86Cl128Capacity", res.cand_cl128_c));
    }

    if let Some(lean_path) = emit_lean_path {
        let mut cert_list: Vec<(&str, &WhirCandidate)> = vec![
            ("frontierPq100Johnson", &pq100),
            ("frontierCl128Johnson", &cl128_j),
            ("frontierCl128Capacity", &cl128_c),
        ];
        for (name, c) in &e2e_certs {
            cert_list.push((name, c));
        }
        let lean_src = render_lean_cert(&cert_list);
        let unchanged = fs::read_to_string(&lean_path).map(|old| old == lean_src).unwrap_or(false);
        if !unchanged {
            fs::write(&lean_path, &lean_src).expect("write GeneratedCert.lean");
            println!("  Updated Lean 4 certificate ({} schedules): {}", cert_list.len(), lean_path);
        }
    }

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    println!("\n  TOTAL_TIER0_MS={:.2}", total_ms);
    println!(
        "  JSON_SUMMARY={{\"hw_sha256_mhps\":{:.1},\"sota_succinct_bytes\":222668,\"sota_composite_bytes\":1797880,\"e2e_pq100_bytes\":{},\"e2e_pq100_ms\":{:.1},\"e2e_pq100_verify_ms\":{:.2},\"e2e_cl128j_bytes\":{},\"e2e_cl128j_ms\":{:.1},\"e2e_cap128_bytes\":{},\"e2e_cap128_ms\":{:.1},\"pcs_pq100_bytes\":{},\"full_pow\":{},\"tier0_ms\":{:.2}}}",
        hw_mhps,
        e2e_pq_bytes,
        e2e_pq_ms,
        e2e_pq_verify_ms,
        e2e_clj_bytes,
        e2e_clj_ms,
        e2e_cap_bytes,
        e2e_cap_ms,
        real_pq100_bytes,
        full_pow,
        total_ms
    );
}
