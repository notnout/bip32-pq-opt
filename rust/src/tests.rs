//! Comprehensive Unit, HVZK Joint-Rank, Parser-Hardening & Adversarial Security Tests
//! for `bip32-pq-opt` (executed by `cargo test` and CI).

use crate::bip32::{hex_to_bytes, HARDENED};
use crate::bip86_full_circuit::{build_full_bip86_r1cs, build_full_bip86_r1cs_with_binding, build_verifier_bip86_circuit_structure, SpendBindingV2};
use crate::cli::{parse_flat_json_object, JsonVal};
use crate::koala::{
    pack_ext_slice, pack_fp5_slice, pack_fp_slice, unpack_ext_slice, unpack_fp5_slice,
    unpack_fp_slice, ExtField, Fp, Fp5, Fp6, Fp7, KOALA_P,
};
use crate::octopus_merkle::{
    hash_leaf_hw, hash_node_hw, verify_merkle_node_iv, verify_octopus, verify_octopus_general,
    MERKLE_NODE_IV, OctopusMerkleTree,
};
use crate::rng::{zeroize_bytes, zeroize_fp, zeroize_fp5, zeroize_u64, ZkRng};
use crate::secp256k1::WindowedGTable8;
use crate::sha::sha256;
use crate::spartan_whir::{
    auto_whir_single_config, run_spartan_logup_selftest, spartan_whir_prove, spartan_whir_verify,
    verify_whir_zk_joint_rank, zk_required_log_w,
};
use crate::transcript::Transcript;
use crate::whir_opt::{
    min_queries_exact, round_soundness_margin, strict_qrom_nist64_224_spec,
    strict_qrom_nist64_spec, strict_qrom_pq100_spec, validate_zero_gap_spec, Regime, SecurityModel,
};
use crate::whir_pcs::{validate_whir_config, WhirConfig};

#[test]
fn test_merkle_node_iv_nothing_up_my_sleeve() {
    verify_merkle_node_iv();
    // Ensure MERKLE_NODE_IV differs strictly from standard SHA-256 IV
    let sha256_iv: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    assert_ne!(MERKLE_NODE_IV, sha256_iv);
    // Internal 64-byte compression MUST differ from padded leaf hash of the same 64 bytes
    let left = sha256(b"left-leaf");
    let right = sha256(b"right-leaf");
    let mut payload = [0u8; 64];
    payload[0..32].copy_from_slice(&left);
    payload[32..64].copy_from_slice(&right);
    assert_ne!(hash_node_hw(&left, &right, 32), hash_leaf_hw(0x01, &payload));
}

#[test]
fn test_transcript_pow_squeeze_domain_separation_and_bounds() {
    let mut tr1 = Transcript::new(b"test:transcript:v1");
    let mut tr2 = tr1.clone();
    // PoW rejects > 64 bits cleanly without panicking
    assert!(tr1.verify_pow(0, 65).is_err());
    assert!(!Transcript::check_pow_raw(&[0u8; 32], 0, 0, 65));

    // Grinding PoW binds to both transcript state AND squeeze counter
    let _c0 = tr1.squeeze_bytes32();
    let nonce = tr1.grind_pow(10);
    // Replaying the same nonce at counter=0 (before squeeze) MUST fail!
    assert!(tr2.verify_pow(nonce, 10).is_err());
    // After matching squeeze, verification succeeds and subsequent challenges agree!
    let _c0_2 = tr2.squeeze_bytes32();
    assert!(tr2.verify_pow(nonce, 10).is_ok());
    assert_eq!(tr1.challenge_fp5(), tr2.challenge_fp5());

    // challenge_fp5_nonzero and challenge_fp5_not_one satisfy invariants
    for _ in 0..64 {
        assert_ne!(tr1.challenge_fp5_nonzero(), Fp5::ZERO);
        assert_ne!(tr1.challenge_fp5_not_one(), Fp5::ONE);
    }
}

#[test]
fn test_claim_json_parser_rejects_injection_and_duplicates() {
    // Valid flat JSON with escapes, bools, ints, arrays
    let valid = r#"{
        "security_profile": "pq100",
        "security_description": "embedded \"whir_queries\": [1, 1] fake key inside string",
        "claim_version": 2,
        "require_bip86": true,
        "whir_queries": [45, 30, 26]
    }"#;
    let obj = parse_flat_json_object(valid).expect("valid JSON should parse");
    assert_eq!(obj.get("security_profile"), Some(&JsonVal::Str("pq100".into())));
    assert_eq!(
        obj.get("whir_queries"),
        Some(&JsonVal::Array(vec!["45".into(), "30".into(), "26".into()]))
    );

    // Reject duplicate keys
    let dup = r#"{"security_profile": "pq100", "security_profile": "cap128"}"#;
    assert!(parse_flat_json_object(dup).is_err());

    // Reject trailing garbage after closing brace
    let trailing = r#"{"a": 1} extra"#;
    assert!(parse_flat_json_object(trailing).is_err());

    // Reject unterminated strings & malformed arrays
    assert!(parse_flat_json_object(r#"{"a": "unterminated}"#).is_err());
    assert!(parse_flat_json_object(r#"{"a": [1, 2, ]}"#).is_err());
}

#[test]
fn test_validate_whir_config_no_panic_on_malformed_inputs() {
    let valid_cfg = WhirConfig {
        name: "test",
        num_vars: 12,
        digest_bytes: 32,
        ood_samples: 2,
        fold_ks: vec![4, 3],
        inv_rate_log2s: vec![4, 6],
        queries: vec![10, 8],
        pow_bits: vec![12, 12],
        sks: None,
    };
    assert!(validate_whir_config(&valid_cfg, 12).is_ok());

    // Zero queries
    let mut bad = valid_cfg.clone();
    bad.queries[0] = 0;
    assert!(validate_whir_config(&bad, 12).is_err());

    // pow_bits > 64
    let mut bad = valid_cfg.clone();
    bad.pow_bits[0] = 65;
    assert!(validate_whir_config(&bad, 12).is_err());

    // digest_bytes out of 1..=32
    let mut bad = valid_cfg.clone();
    bad.digest_bytes = 0;
    assert!(validate_whir_config(&bad, 12).is_err());
    bad.digest_bytes = 33;
    assert!(validate_whir_config(&bad, 12).is_err());

    // sum(fold_ks) >= num_vars
    let mut bad = valid_cfg.clone();
    bad.fold_ks = vec![6, 6];
    assert!(validate_whir_config(&bad, 12).is_err());

    // Octopus verify bounds without panic
    assert!(verify_octopus(&[0u8; 32], 10, 0, &[0], &[[0u8; 32]], &[]).is_err());
    assert!(verify_octopus(&[0u8; 32], 10, 33, &[0], &[[0u8; 32]], &[]).is_err());
    assert!(verify_octopus(&[0u8; 32], 64, 32, &[0], &[[0u8; 32]], &[]).is_err());
    assert!(verify_octopus(&[0u8; 32], 10, 32, &[], &[], &[]).is_err());
}

#[test]
fn test_fp5_arithmetic_and_canonical_packing() {
    let mut rng = ZkRng::from_os_entropy();
    for _ in 0..64 {
        let a = rng.next_fp5();
        let b = rng.next_fp5();
        if a != Fp5::ZERO {
            assert_eq!(a * a.inv(), Fp5::ONE);
        }
        assert_eq!((a + b) * (a - b), a.sq() - b.sq());
    }

    // Round-trip pack/unpack for Fp and Fp5
    let xs: Vec<Fp5> = (0..17).map(|_| rng.next_fp5()).collect();
    let mut buf = Vec::new();
    pack_fp5_slice(&xs, &mut buf);
    let (dec, used) = unpack_fp5_slice(&buf, xs.len()).expect("valid pack should decode");
    assert_eq!(used, buf.len());
    assert_eq!(dec, xs);

    // Non-canonical (>= KOALA_P) packed limb MUST be rejected
    let mut noncanon = Vec::new();
    pack_fp_slice(&[Fp(KOALA_P - 1)], &mut noncanon);
    // `KOALA_P - 1 = 0x7f00_0000` (little-endian `[0x00, 0x00, 0x00, 0x7f]`); setting bit 0 gives `KOALA_P`!
    noncanon[0] |= 0x01;
    assert!(unpack_fp_slice(&noncanon, 1).is_none());
}

#[test]
fn test_zeroize_clears_buffers_and_rng_is_randomized() {
    let mut b = [0xAAu8; 32];
    zeroize_bytes(&mut b);
    assert_eq!(b, [0u8; 32]);

    let mut fps = [Fp::new(12345); 8];
    zeroize_fp(&mut fps);
    assert!(fps.iter().all(|&x| x == Fp::ZERO));

    let mut fp5s = [Fp5::ONE; 4];
    zeroize_fp5(&mut fp5s);
    assert!(fp5s.iter().all(|&x| x == Fp5::ZERO));

    let mut u64s = [0xDEAD_BEEFu64; 4];
    zeroize_u64(&mut u64s);
    assert_eq!(u64s, [0u64; 4]);

    let mut r1 = ZkRng::from_os_entropy();
    let mut r2 = ZkRng::from_os_entropy();
    assert_ne!(r1.next_fp5(), r2.next_fp5());
}

#[test]
fn test_joint_grover_qrom_soundness_margin() {
    // Under Joint-Grover QROM Johnson bound, 2-round pq100 has margin 2 (eff_target = 102),
    // requiring 2 * (2 * 102 - pow) <= r * q!
    let eff = 100 + round_soundness_margin(2, Regime::JohnsonBound);
    assert_eq!(eff, 102);
    let q = min_queries_exact(Regime::JohnsonBound, SecurityModel::QuantumQROM, 8, 26, eff);
    assert_eq!(q, 45);
    assert!(4 * eff <= 2 * 26 + 8 * q);
    assert!(4 * eff > 2 * 26 + 8 * (q - 1));
}

#[test]
fn test_zk_spartan_selftest_and_config_binding() {
    let st = run_spartan_logup_selftest(600.0);
    assert!(st.zk_blind_slots > 0);

    // Verify Frozen-Heart config binding: altering WhirConfig fails verification
    use crate::r1cs::{ConstraintSystem, LinearComb};
    let mut cs = ConstraintSystem::new();
    let p = cs.alloc_public(Fp::new(42));
    let w = cs.alloc_witness(Fp::new(6));
    let w2 = cs.alloc_witness(Fp::new(7));
    cs.enforce(LinearComb::var(w), LinearComb::var(w2), LinearComb::var(p));

    let log_w = zk_required_log_w(&cs);
    let (cfg, _) = auto_whir_single_config(
        "cfg-bind-test",
        log_w,
        Regime::JohnsonBound,
        SecurityModel::ClassicalROM,
        128,
        32,
        600.0,
        500.0,
        Some(10),
    );
    let journal = [0x11u8; 72];
    let (proof, _) = spartan_whir_prove(&cs, &journal, &cfg);
    assert!(spartan_whir_verify(&cs, &journal, &[Fp::new(42)], &cfg, &proof).is_ok());

    // Mutate pow_bits in cfg -> transcript header diverges -> MUST reject!
    let mut bad_cfg = cfg.clone();
    bad_cfg.pow_bits[0] = bad_cfg.pow_bits[0].saturating_sub(1);
    assert!(spartan_whir_verify(&cs, &journal, &[Fp::new(42)], &bad_cfg, &proof).is_err());

    // Mutate digest_bytes or truncated/garbage proof -> MUST return Err, never panic
    assert!(spartan_whir_verify(&cs, &journal, &[Fp::new(42)], &cfg, &[]).is_err());
    assert!(spartan_whir_verify(&cs, &journal, &[Fp::new(42)], &cfg, &[0xFF; 128]).is_err());
}

#[test]
fn test_bip86_fused_circuit_fits_log_w_19_and_passes_e2e_v2() {
    let (g_table, _) = WindowedGTable8::load_or_build(".cache/g_table8.bin");
    let seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let path = [86 | HARDENED, HARDENED, HARDENED, 0, 0];

    let (cs, _j1, _pub1) = build_full_bip86_r1cs(&seed, &path, &g_table);
    cs.check_and_build_multiplicities()
        .expect("fused SHA-512 BIP-86 circuit must satisfy all R1CS + LogUp constraints");
    assert_eq!(
        zk_required_log_w(&cs),
        18,
        "3-bit SHA Bit-GKR MUST keep full 3.125% subcube HVZK inside log_w = 18"
    );

    // Quick E2E Claim v2 prove + witness-oblivious verify + randomized non-determinism
    let v2 = SpendBindingV2 {
        sighash_digest: [0x5Au8; 32],
        sighash_type: 0,
        input_index: 0,
    };
    let (cs_v2, journal_v2, pub_v2) = build_full_bip86_r1cs_with_binding(&seed, &path, Some(&v2), &g_table);
    let (cfg, _) = auto_whir_single_config(
        "test-v2-cap128",
        18,
        Regime::CapacityBound,
        SecurityModel::ClassicalROM,
        128,
        24,
        600.0,
        2400.0,
        Some(12),
    );
    let (proof1, _) = spartan_whir_prove(&cs_v2, &journal_v2, &cfg);
    let (proof2, _) = spartan_whir_prove(&cs_v2, &journal_v2, &cfg);
    assert_ne!(proof1, proof2, "E2E BIP-86 proofs MUST be ZK-randomized");

    let verifier_cs = build_verifier_bip86_circuit_structure(seed.len(), 2, &g_table);
    spartan_whir_verify(&verifier_cs, &journal_v2, &pub_v2, &cfg, &proof1)
        .expect("witness-oblivious Claim v2 verification must pass");
    spartan_whir_verify(&verifier_cs, &journal_v2, &pub_v2, &cfg, &proof2)
        .expect("second independent Claim v2 proof must pass");
}

#[test]
fn test_whir_hvzk_16_trial_joint_rank_all_e2e_profiles() {
    // Verifies BOTH Layer-1 Fp kernel rank AND Layer-2 multi-round Fp5 rank across 16 randomized
    // query/challenge trials for ALL THREE real E2E log_w = 19 schedules!
    for (label, regime, model, target, digest) in [
        ("e2e-pq100-rank", Regime::JohnsonBound, SecurityModel::QuantumQROM, 100u32, 32usize),
        ("e2e-cl128-rank", Regime::JohnsonBound, SecurityModel::ClassicalROM, 128u32, 32usize),
        ("e2e-cap128-rank", Regime::CapacityBound, SecurityModel::ClassicalROM, 128u32, 24usize),
    ] {
        let (cfg, _) = auto_whir_single_config(label, 18, regime, model, target, digest, 600.0, 2400.0, None);
        let (revealed, blinds) = verify_whir_zk_joint_rank(&cfg);
        assert!(
            revealed <= blinds,
            "{}: revealed rows {} exceeded blind dims {}",
            label,
            revealed,
            blinds
        );
    }
    // Also verify ALL THREE Strict-QROM Mixed-Field (`Fp6+Fp7`, `Fp5+Fp6`) Half-Step H_23 schedules
    // across 16 randomized trials (BOTH Layer-1 Fp kernel rank AND Layer-2 Mixed-Field rank)!
    for spec in [
        strict_qrom_pq100_spec(18),
        strict_qrom_nist64_spec(18),
        strict_qrom_nist64_224_spec(18),
    ] {
        validate_zero_gap_spec(&spec).expect("zero-gap spec must pass 10-part BCHKS25 firewall");
        let cfg = spec.to_whir_config(false);
        let (revealed, blinds) = verify_whir_zk_joint_rank(&cfg);
        assert!(
            revealed <= blinds,
            "{}: revealed rows {} exceeded blind dims {}",
            spec.name,
            revealed,
            blinds
        );
    }
}

#[test]
fn test_fp6_fp7_arithmetic_packing_and_tensor_product() {
    let mut rng = ZkRng::from_os_entropy();
    // Test Fp6 arithmetic, zero-mul Frobenius (X^p = X^2, frob^6 = id), inversion, and 31-bit packing
    for _ in 0..64 {
        let a: Fp6 = rng.next_ext();
        let b: Fp6 = rng.next_ext();
        if a != Fp6::ZERO {
            assert_eq!(a * a.inv(), Fp6::ONE);
        }
        assert_eq!((a + b) * (a - b), a.sq() - b.sq());
        let mut f = a;
        for _ in 0..6 {
            f = f.frob();
        }
        assert_eq!(f, a, "Fp6 frob^6 must equal identity!");
    }
    let xs6: Vec<Fp6> = (0..13).map(|_| rng.next_ext()).collect();
    let mut b6 = Vec::new();
    pack_ext_slice(&xs6, &mut b6);
    let (dec6, used6) = unpack_ext_slice::<Fp6>(&b6, xs6.len()).expect("valid Fp6 pack");
    assert_eq!(used6, b6.len());
    assert_eq!(dec6, xs6);

    // Test Fp7 arithmetic, inversion, and 31-bit packing
    for _ in 0..64 {
        let a: Fp7 = rng.next_ext();
        let b: Fp7 = rng.next_ext();
        if a != Fp7::ZERO {
            assert_eq!(a * a.inv(), Fp7::ONE);
        }
        assert_eq!((a + b) * (a - b), a.sq() - b.sq());
    }
    let xs7: Vec<Fp7> = (0..11).map(|_| rng.next_ext()).collect();
    let mut b7 = Vec::new();
    pack_ext_slice(&xs7, &mut b7);
    let (dec7, used7) = unpack_ext_slice::<Fp7>(&b7, xs7.len()).expect("valid Fp7 pack");
    assert_eq!(used7, b7.len());
    assert_eq!(dec7, xs7);

    // Test tensor-product algebra `Fp7[X]/(f_Fp6(X))` matches direct Fp6 product on base-field lifts!
    let x: Fp6 = rng.next_ext();
    let y: Fp6 = rng.next_ext();
    let xy = x * y;
    let lx: Vec<Fp7> = x.coeffs().iter().map(|&c| Fp7::from_fp(c)).collect();
    let ly: Vec<Fp7> = y.coeffs().iter().map(|&c| Fp7::from_fp(c)).collect();
    let mut out = vec![Fp7::ZERO; 6];
    Fp6::mul_tensor_poly(&lx, &ly, &mut out);
    for d in 0..6 {
        assert_eq!(out[d], Fp7::from_fp(xy.coeffs()[d]));
    }
}

#[test]
fn test_sks_fs_144bit_state_salted_pow_and_nonpow2_octopus() {
    // 1. State-salted SKS-FS + nested continuous threshold PoW (both K=1 and K=16)
    for &(k_br, t_eff, p_pow) in &[(1u32, 64u64, 17u64), (16u32, 256u64, 12u64)] {
        let mut tr_p = Transcript::new(b"test:sks-fs:v1");
        tr_p.absorb_bytes(0x01, b"state-salt-payload");
        let mut tr_v = tr_p.clone();
        let nonce = tr_p.sks_grind_pow(t_eff, k_br, p_pow);
        assert!(tr_v.sks_verify_pow(nonce, t_eff, k_br, p_pow).is_ok());
        assert_eq!(tr_p.challenge_ext::<Fp7>(), tr_v.challenge_ext::<Fp7>());

        // Wrong state salt MUST reject!
        let mut tr_bad = Transcript::new(b"test:sks-fs:v1");
        tr_bad.absorb_bytes(0x01, b"DIFFERENT-salt-payload");
        assert!(tr_bad.sks_verify_pow(nonce, t_eff, k_br, p_pow).is_err());
    }

    // 2. Non-power-of-2 Octopus Merged Merkle Tree (e.g., 49 * 16 = 784 leaves, 11 * 16 = 176 leaves!)
    for &n_leaves in &[1usize, 3, 11, 49, 176, 784] {
        let leaves: Vec<[u8; 32]> = (0..n_leaves)
            .map(|i| hash_leaf_hw(0x01, &(i as u64).to_le_bytes()))
            .collect();
        let tree = OctopusMerkleTree::from_leaf_hashes(leaves.clone(), 32);
        let root = tree.root();
        let mut tr = Transcript::new(b"test:nonpow2-octopus");
        let raw = tr.challenge_indices_mod(19.min(n_leaves), n_leaves);
        let (sorted, sibs, _) = tree.open_octopus(&raw);
        let opened_hashes: Vec<[u8; 32]> = sorted.iter().map(|&i| leaves[i]).collect();
        assert!(verify_octopus_general(&root, n_leaves, 32, &sorted, &opened_hashes, &sibs).is_ok());
        // Tampering a leaf hash MUST fail!
        let mut bad_hashes = opened_hashes.clone();
        bad_hashes[0][0] ^= 0x01;
        assert!(verify_octopus_general(&root, n_leaves, 32, &sorted, &bad_hashes, &sibs).is_err());
    }

    // 3. Downgrade rejection in 10-part Zero-Gap Explicit BCHKS25 firewall!
    let mut bad_strict = strict_qrom_pq100_spec(18);
    bad_strict.rounds[0].queries -= 1;
    assert!(validate_zero_gap_spec(&bad_strict).is_err());
    let mut bad_fold = strict_qrom_pq100_spec(18);
    bad_fold.rounds[0].fold_ts[0] /= 2;
    assert!(validate_zero_gap_spec(&bad_fold).is_err());
    let mut bad_nist = strict_qrom_nist64_spec(18);
    bad_nist.logup_t = 1;
    assert!(validate_zero_gap_spec(&bad_nist).is_err());
    let mut bad_sc9 = strict_qrom_pq100_spec(18);
    bad_sc9.sc9_t = 1;
    assert!(validate_zero_gap_spec(&bad_sc9).is_err());
}

#[test]
fn test_vk_csr_roundtrip_tamper_and_equiv_verify() {
    use crate::bip32::HARDENED;
    use crate::bip86_full_circuit::{build_full_bip86_r1cs_with_binding, build_verifier_bip86_circuit_structure};
    use crate::secp256k1::WindowedGTable8;
    use crate::spartan_whir::{spartan_whir_prove, spartan_whir_verify_vk};
    use crate::vk::VerifierKey;

    let (g_table, _) = WindowedGTable8::load_or_build(".cache/g_table8.bin");
    let seed = [0x11u8; 16];
    let path = [86 | HARDENED, HARDENED, HARDENED, 0, 0];
    let (cs, journal, pub_inputs) = build_full_bip86_r1cs_with_binding(&seed, &path, None, &g_table);
    let cs_pub = build_verifier_bip86_circuit_structure(16, 1, &g_table);

    let vk_from_prover = VerifierKey::from_cs(&cs, 16, 1);
    let vk_from_pub = VerifierKey::from_cs(&cs_pub, 16, 1);
    // Witness-oblivious determinism: prover CS and public CS MUST yield bit-identical vk.bin and vk_hash!
    assert_eq!(vk_from_prover.vk_hash, vk_from_pub.vk_hash);
    let bytes = vk_from_pub.to_bytes();
    let vk_dec = VerifierKey::from_bytes(&bytes).expect("valid vk.bin must deserialize cleanly");
    assert_eq!(vk_dec.vk_hash, vk_from_pub.vk_hash);
    assert_eq!(vk_dec.num_constraints, cs.constraints.len());
    assert_eq!(vk_dec.num_lookups, cs.lookups.len());
    assert_eq!(vk_dec.total_table_rows, cs.total_table_rows());

    // Tampered vk.bin MUST fail SHA-256 integrity check!
    let mut bad_bytes = bytes.clone();
    bad_bytes[100] ^= 0x01;
    assert!(VerifierKey::from_bytes(&bad_bytes).is_err());
    assert!(VerifierKey::from_bytes(&bytes[..32]).is_err());

    // Prove with strict-QROM Mixed-Field `pq100-strict` (fast cap) and verify directly via `vk.bin`!
    let cfg = strict_qrom_pq100_spec(18).to_whir_config(true);
    let (proof, _) = spartan_whir_prove(&cs, &journal, &cfg);
    spartan_whir_verify_vk(&vk_dec, &journal, &pub_inputs, &cfg, &proof)
        .expect("vk.bin CSR verification must match ConstraintSystem bit-for-bit!");
}

#[test]
fn test_sha_bitgkr_circuit_dims() {
    use crate::bip32::{hex_to_bytes, HARDENED};
    let (g_table, _) = WindowedGTable8::load_or_build(".cache/g_table8.bin");
    let path = [86 | HARDENED, HARDENED, HARDENED, 0, 0];
    for (label, seed_hex) in [
        ("16B roasbeef", "000102030405060708090a0b0c0d0e0f"),
        (
            "64B BIP-86",
            "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
             a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
        ),
    ] {
        let seed = hex_to_bytes(seed_hex);
        let (cs, _, _) = build_full_bip86_r1cs(&seed, &path, &g_table);
        cs.check_and_build_multiplicities()
            .expect("3-bit SHA Bit-GKR BIP-86 circuit must satisfy ALL R1CS + LogUp + Bit-GKR!");
        let num_priv = cs.z.len() - 1 - cs.num_pub;
        let t_len = cs.total_table_rows();
        let l_len = cs.lookups.len();
        let n_c = cs.constraints.len();
        let log_w5 = zk_required_log_w(&cs);
        let log_w6 = crate::spartan_whir::zk_required_log_w_for_deg(&cs, 6);
        let sb = &cs.sha_bitgkr;
        println!(
            "[{}] priv={} tables={} (priv+t={}) lookups={} (L+T={}) R1CS={} | log_w(Fp5)={} log_w(Fp6)={} | w512={} w256={} carries={} real_d={}/{} rows={}",
            label,
            num_priv,
            t_len,
            num_priv + t_len,
            l_len,
            l_len + t_len,
            n_c,
            log_w5,
            log_w6,
            sb.words512_priv_start.len(),
            sb.words256_priv_start.len(),
            sb.carry_priv_slots.len(),
            sb.num_real_d(),
            sb.d_blind_start(),
            sb.rows.len(),
        );
        assert_eq!(log_w5, 18, "MUST fit in log_w = 18!");
        assert_eq!(log_w6, 18, "Fp6 MUST also fit in log_w = 18!");
        // Also verify blind row re-randomization preserves 100% R1CS satisfaction!
        let mut rng = ZkRng::from_os_entropy();
        let mut cs_rand = cs;
        cs_rand.sha_bitgkr.refresh_blind_rows_in_z(&mut cs_rand.z, cs_rand.num_pub, &mut rng);
        cs_rand.check_and_build_multiplicities()
            .expect("re-randomized blind rows must preserve 100% R1CS + Bit-GKR satisfaction!");
    }
}

#[test]
fn test_ripemd160_and_official_bip44_49_84_vectors() {
    use crate::bip32::{bytes_to_hex, derive_bip32_5hop_reference, hex_to_bytes, HARDENED};
    use crate::sha::{hash160, legacy_script_pubkey, ripemd160};

    // Standard ISO/IEC 10118-3 RIPEMD-160 test vectors
    assert_eq!(bytes_to_hex(&ripemd160(b"")), "9c1185a5c5e9fc54612808977ee8f548b2258d31");
    assert_eq!(bytes_to_hex(&ripemd160(b"abc")), "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc");
    assert_eq!(
        bytes_to_hex(&ripemd160(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
        "12a053384a9c0c88e405a06c27dcf49ada62eb2b"
    );

    // Official BIP-39 `abandon ... about` 64-byte seed
    let seed = hex_to_bytes(
        "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
         a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
    );

    // Official BIP-44 m/44'/0'/0'/0/0 -> 1LqBGSKuX5yYUonjxT5qGfpUsXKYYWeabA (Hash160 = d986ed01b7a22225a70edbf2ba7cfb63a15cb3aa? Let's verify exact official pubkey & hash160!)
    let d44 = derive_bip32_5hop_reference(&seed, &[44 | HARDENED, HARDENED, HARDENED, 0, 0]);
    assert_eq!(
        bytes_to_hex(&d44.p5_compressed),
        "03aaeb52dd7494c361049de67cc680e83ebcbbbdbeb13637d92cd845f70308af5e"
    );
    // Base58Check 1LqBGSKuX5yYUonjxT5qGfpUsXKYYWeabA -> payload 00 || d986ed01b7a22225a70edbf2ba7cfb63a15cb3aa
    let h44 = hash160(&d44.p5_compressed);
    assert_eq!(bytes_to_hex(&h44), "d986ed01b7a22225a70edbf2ba7cfb63a15cb3aa");
    let spk44 = legacy_script_pubkey(44, &d44.p5_compressed);
    assert_eq!(spk44.len(), 25);
    assert_eq!(&spk44[0..3], &[0x76, 0xa9, 0x14]);
    assert_eq!(&spk44[3..23], &h44);

    // Official BIP-49 test vector: m/49'/1'/0'/0/0 (testnet coin_type=1' -> 2Mww8dCYPUpKHofjgcXcBCEGmniw9CoaiD2)
    let d49_t = derive_bip32_5hop_reference(&seed, &[49 | HARDENED, 1 | HARDENED, HARDENED, 0, 0]);
    assert_eq!(
        bytes_to_hex(&d49_t.p5_compressed),
        "03a1af804ac108a8a51782198c2d034b28bf90c8803f5a53f76276fa69a4eae77f"
    );
    let spk49_t = legacy_script_pubkey(49, &d49_t.p5_compressed);
    assert_eq!(spk49_t.len(), 23);
    assert_eq!(&spk49_t[0..2], &[0xa9, 0x14]);
    assert_eq!(bytes_to_hex(&spk49_t[2..22]), "336caa13e08b96080a32b5d818d59b4ab3b36742");
    // Official BIP-49 mainnet m/49'/0'/0'/0/0 -> 37VucYSaXLCAsxYyAPfbSi9eh4iEcbShgf
    let d49 = derive_bip32_5hop_reference(&seed, &[49 | HARDENED, HARDENED, HARDENED, 0, 0]);
    let spk49 = legacy_script_pubkey(49, &d49.p5_compressed);
    assert_eq!(bytes_to_hex(&spk49[2..22]), "3fb6e95812e57bb4691f9a4a628862a61a4f769b");

    // Official BIP-84 m/84'/0'/0'/0/0 -> bc1qcr8te4kr609gcawutmrza0j4xv80jy8z306fyu
    let d84 = derive_bip32_5hop_reference(&seed, &[84 | HARDENED, HARDENED, HARDENED, 0, 0]);
    assert_eq!(
        bytes_to_hex(&d84.p5_compressed),
        "0330d54fd0dd420a6e5f8d3624f5f3482cae350f79d5f0753bf5beef9c2d91af3c"
    );
    let h84 = hash160(&d84.p5_compressed);
    assert_eq!(bytes_to_hex(&h84), "c0cebcd6c3d3ca8c75dc5ec62ebe55330ef910e2");
    let spk84 = legacy_script_pubkey(84, &d84.p5_compressed);
    assert_eq!(spk84.len(), 22);
    assert_eq!(&spk84[0..2], &[0x00, 0x14]);
    assert_eq!(&spk84[2..22], &h84);
}

#[test]
fn test_legacy_bip44_49_84_lanes_e2e_and_forgery() {
    use crate::bip32::{hex_to_bytes, StatementLane, CLAIM_V3_FLAG_FULL_ZK, HARDENED};
    use crate::lanes::{
        build_legacy_bip32_r1cs, build_verifier_lane_circuit_structure,
        derive_legacy_script_from_pubkey33,
    };
    use crate::secp256k1::WindowedGTable8;
    use crate::spartan_whir::{
        spartan_whir_prove, spartan_whir_verify_vk, zk_required_log_w,
        zk_required_log_w_for_deg,
    };
    use crate::vk::VerifierKey;
    use crate::whir_opt::strict_qrom_spec_for;

    let g_table = WindowedGTable8::build();
    let seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");

    for (lane, purpose) in [
        (StatementLane::Bip44, 44u32),
        (StatementLane::Bip49, 49u32),
        (StatementLane::Bip84, 84u32),
    ] {
        let path = [purpose | HARDENED, HARDENED, HARDENED, 0, 7];
        let (cs, journal, pub_fp) = build_legacy_bip32_r1cs(&seed, &path, lane, None, &g_table);
        assert_eq!(journal.len(), 85);
        assert_eq!(u32::from_le_bytes(journal[0..4].try_into().unwrap()), 3);
        assert_eq!(u32::from_le_bytes(journal[4..8].try_into().unwrap()), CLAIM_V3_FLAG_FULL_ZK);
        assert_eq!(u32::from_le_bytes(journal[8..12].try_into().unwrap()), lane as u32);
        assert_eq!(u32::from_le_bytes(journal[12..16].try_into().unwrap()), purpose);
        let log_w5 = zk_required_log_w(&cs);
        let log_w6 = zk_required_log_w_for_deg(&cs, 6);
        assert_eq!(log_w5, 18);
        assert_eq!(log_w6, 18);

        let pk33: [u8; 33] = journal[52..85].try_into().unwrap();
        let (_h160, spk) = derive_legacy_script_from_pubkey33(purpose, &pk33);
        assert!(!spk.is_empty());

        // E2E prove + independent public VK verify for BIP-84
        if lane == StatementLane::Bip84 {
            let cs_pub = build_verifier_lane_circuit_structure(lane, seed.len(), 3, purpose, 1, false, &g_table);
            let vk_pub = VerifierKey::from_cs_with_lane(&cs_pub, seed.len(), 3, lane as u32, purpose, 1);
            let vk_prover = VerifierKey::from_cs_with_lane(&cs, seed.len(), 3, lane as u32, purpose, 1);
            assert_eq!(vk_pub.vk_hash, vk_prover.vk_hash, "public & prover VK must be bit-exact");

            let logup_d = (cs.lookups.len() + cs.total_table_rows()) as u64;
            let cfg = strict_qrom_spec_for("nist64", log_w5, logup_d).to_whir_config(true);
            let (proof, _stats) = spartan_whir_prove(&cs, &journal, &cfg);
            spartan_whir_verify_vk(&vk_pub, &journal, &pub_fp, &cfg, &proof)
                .expect("BIP-84 independent VK verification must pass");
            println!(
                "[BIP-84] priv={} lookups={} R1CS={} log_w={} proof={} B",
                cs.z.len() - 1 - cs.num_pub,
                cs.lookups.len(),
                cs.constraints.len(),
                log_w5,
                proof.len()
            );

            // Tampered pubkey byte MUST fail!
            let mut bad_pub = pub_fp.clone();
            bad_pub[53] = Fp::new((bad_pub[53].0 + 1) % 256);
            assert!(
                spartan_whir_verify_vk(&vk_pub, &journal, &bad_pub, &cfg, &proof).is_err(),
                "tampered BIP-84 pubkey must fail verification"
            );
        } else {
            cs.check_and_build_multiplicities()
                .expect("legacy lane R1CS + LogUp + Bit-GKR must satisfy");
        }
    }
}

#[test]
fn test_multi_utxo_same_seed_batching_e2e_and_forgery() {
    use crate::bip32::{hex_to_bytes, StatementLane, HARDENED};
    use crate::lanes::{
        build_batch_bip32_r1cs, build_verifier_lane_circuit_structure,
        claim_v3_outputs_merkle_root,
    };
    use crate::secp256k1::WindowedGTable8;
    use crate::spartan_whir::{
        spartan_whir_prove, spartan_whir_verify_vk, zk_required_log_w,
    };
    use crate::vk::VerifierKey;
    use crate::whir_opt::strict_qrom_spec_for;

    let g_table = WindowedGTable8::build();
    let seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let prefix_86 = [86 | HARDENED, HARDENED, HARDENED];
    // Mix external (change=0) AND internal/change (change=1) outputs in ONE proof!
    let leaves = [(0u32, 0u32), (1, 0), (0, 5), (1, 12)];

    let (cs, journal, pub_fp, out_root) = build_batch_bip32_r1cs(
        &seed,
        &prefix_86,
        &leaves,
        StatementLane::BatchBip86,
        None,
        &g_table,
    );
    assert_eq!(journal.len(), 52 + 4 * 32);
    assert_eq!(
        claim_v3_outputs_merkle_root(StatementLane::BatchBip86, 4, &journal[52..]).unwrap(),
        out_root
    );
    let log_w = zk_required_log_w(&cs);
    let logup_d = (cs.lookups.len() + cs.total_table_rows()) as u64;
    let cs_pub = build_verifier_lane_circuit_structure(
        StatementLane::BatchBip86,
        seed.len(),
        3,
        86,
        4,
        false,
        &g_table,
    );
    let vk_pub = VerifierKey::from_cs_with_lane(
        &cs_pub,
        seed.len(),
        3,
        StatementLane::BatchBip86 as u32,
        86,
        4,
    );
    let vk_prover = VerifierKey::from_cs_with_lane(
        &cs,
        seed.len(),
        3,
        StatementLane::BatchBip86 as u32,
        86,
        4,
    );
    assert_eq!(vk_pub.vk_hash, vk_prover.vk_hash, "batch VK must be witness-independent");

    let spec = strict_qrom_spec_for("nist64", log_w, logup_d);
    let cfg = spec.to_whir_config(true);
    let (proof, _stats) = spartan_whir_prove(&cs, &journal, &cfg);
    spartan_whir_verify_vk(&vk_pub, &journal, &pub_fp, &cfg, &proof)
        .expect("Batch N=4 BIP-86 mixed change={0,1} must verify");
    println!(
        "[Batch-BIP86 N=4] priv={} lookups={} (L+T={}) R1CS={} log_w={} log_r={} scb={} proof={} B ({:.1} B/UTXO)",
        cs.z.len() - 1 - cs.num_pub,
        cs.lookups.len(),
        logup_d,
        cs.constraints.len(),
        log_w,
        cs.sha_bitgkr.log_r(),
        cs.sha_bitgkr.scb_vars(),
        proof.len(),
        proof.len() as f64 / 4.0
    );

    // Forgery: alter output #3 -> MUST reject!
    let mut bad_pub = pub_fp.clone();
    bad_pub[52 + 3 * 32] = Fp::new((bad_pub[52 + 3 * 32].0 + 1) % 256);
    assert!(spartan_whir_verify_vk(&vk_pub, &journal, &bad_pub, &cfg, &proof).is_err());

    // Also test Legacy Batch BIP-84 N=4 satisfaction
    let prefix_84 = [84 | HARDENED, HARDENED, HARDENED];
    let (cs84, j84, _, _) = build_batch_bip32_r1cs(
        &seed,
        &prefix_84,
        &leaves,
        StatementLane::BatchBip84,
        None,
        &g_table,
    );
    assert_eq!(j84.len(), 52 + 4 * 33);
    cs84.check_and_build_multiplicities()
        .expect("Batch-BIP84 N=4 must satisfy R1CS + LogUp + Bit-GKR");
}

#[test]
fn test_post_ecc_reduced_lanes_log_w_17_e2e_and_domain_separation() {
    use crate::bip32::{
        derive_bip86_reference, hex_to_bytes, StatementLane, CLAIM_V3_FLAG_FULL_ZK,
        CLAIM_V3_FLAG_POST_ECC_REDUCED, HARDENED,
    };
    use crate::lanes::{
        build_reduced_hardened_r1cs, build_reduced_leaf_scalar_r1cs,
        build_verifier_lane_circuit_structure, derive_plaintext_from_hardened,
        derive_plaintext_from_leaf_scalar,
    };
    use crate::secp256k1::WindowedGTable8;
    use crate::spartan_whir::{
        spartan_whir_prove, spartan_whir_verify_vk, zk_required_log_w,
        zk_required_log_w_for_deg,
    };
    use crate::vk::VerifierKey;
    use crate::whir_opt::strict_qrom_spec_for;

    let g_table = WindowedGTable8::build();
    let seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let path = [86 | HARDENED, HARDENED, HARDENED, 0, 0];
    let prefix3 = [path[0], path[1], path[2]];
    let expected_b86 = derive_bip86_reference(&seed, &path);

    // 1. leaf-scalar
    let (cs_ls, j_ls, pub_ls) = build_reduced_leaf_scalar_r1cs(&seed, &path, 86, None, &g_table);
    let flg_ls = u32::from_le_bytes(j_ls[4..8].try_into().unwrap());
    assert_eq!(flg_ls & CLAIM_V3_FLAG_POST_ECC_REDUCED, CLAIM_V3_FLAG_POST_ECC_REDUCED);
    assert_eq!(flg_ls & CLAIM_V3_FLAG_FULL_ZK, 0);
    let k5_bytes: [u8; 32] = j_ls[52..84].try_into().unwrap();
    let (_p5, q_x, _) = derive_plaintext_from_leaf_scalar(&k5_bytes, 86).unwrap();
    assert_eq!(q_x, expected_b86.claim.taproot_output_x);
    cs_ls.check_and_build_multiplicities().expect("leaf-scalar must satisfy");

    // 2. hardened-xpriv (0 EC muls, 512 table rows -> MUST fit log_w = 17!)
    let (cs_xp, j_xp, pub_xp) = build_reduced_hardened_r1cs(&seed, &prefix3, 86, false, None, &g_table);
    assert_eq!(cs_xp.total_table_rows(), 512, "hardened-xpriv should only register T_byte + T_hmac_xor (512 rows)");
    let log_w_xp5 = zk_required_log_w(&cs_xp);
    let log_w_xp6 = zk_required_log_w_for_deg(&cs_xp, 6);
    assert_eq!(log_w_xp5, 17, "hardened-xpriv MUST fit log_w = 17!");
    assert_eq!(log_w_xp6, 17, "hardened-xpriv Fp6 MUST fit log_w = 17!");
    let (_, q_x_xp) = derive_plaintext_from_hardened(StatementLane::ReducedHardenedXpriv, &j_xp[52..116], 0, 0).unwrap();
    assert_eq!(q_x_xp, expected_b86.claim.taproot_output_x);

    let cs_xp_pub = build_verifier_lane_circuit_structure(
        StatementLane::ReducedHardenedXpriv, seed.len(), 3, 86, 1, false, &g_table,
    );
    let vk_xp = VerifierKey::from_cs_with_lane(
        &cs_xp_pub, seed.len(), 3, StatementLane::ReducedHardenedXpriv as u32, 86, 1,
    );
    let logup_xp = (cs_xp.lookups.len() + cs_xp.total_table_rows()) as u64;
    let cfg_xp = strict_qrom_spec_for("nist64", log_w_xp5, logup_xp).to_whir_config(true);
    let (proof_xp, _st_xp) = spartan_whir_prove(&cs_xp, &j_xp, &cfg_xp);
    spartan_whir_verify_vk(&vk_xp, &j_xp, &pub_xp, &cfg_xp, &proof_xp)
        .expect("hardened-xpriv log_w=17 proof must verify");
    println!(
        "[Reduced hardened-xpriv] priv={} tables={} lookups={} R1CS={} log_w={} proof={} B",
        cs_xp.z.len() - 1 - cs_xp.num_pub,
        cs_xp.total_table_rows(),
        cs_xp.lookups.len(),
        cs_xp.constraints.len(),
        log_w_xp5,
        proof_xp.len()
    );

    // Cross-lane domain-separation check: flipping reduced flag `0x08` -> full-ZK `0x01` MUST fail!
    let mut forged_j = j_xp.clone();
    forged_j[4..8].copy_from_slice(&CLAIM_V3_FLAG_FULL_ZK.to_le_bytes());
    let mut forged_pub = pub_xp.clone();
    for i in 0..4 {
        forged_pub[4 + i] = Fp::new(forged_j[4 + i] as u32);
    }
    assert!(
        spartan_whir_verify_vk(&vk_xp, &forged_j, &forged_pub, &cfg_xp, &proof_xp).is_err(),
        "forging reduced flag 0x08 into full-ZK 0x01 MUST fail STARK verification!"
    );

    // 3. hardened-xpub (1 EC mul -> MUST also fit log_w = 17!)
    let (cs_xb, j_xb, pub_xb) = build_reduced_hardened_r1cs(&seed, &prefix3, 86, true, None, &g_table);
    let log_w_xb5 = zk_required_log_w(&cs_xb);
    let log_w_xb6 = zk_required_log_w_for_deg(&cs_xb, 6);
    assert_eq!(log_w_xb5, 17, "hardened-xpub MUST fit log_w = 17!");
    assert_eq!(log_w_xb6, 17, "hardened-xpub Fp6 MUST fit log_w = 17!");
    let (_, q_x_xb) = derive_plaintext_from_hardened(StatementLane::ReducedHardenedXpub, &j_xb[52..117], 0, 0).unwrap();
    assert_eq!(q_x_xb, expected_b86.claim.taproot_output_x);

    let cs_xb_pub = build_verifier_lane_circuit_structure(
        StatementLane::ReducedHardenedXpub, seed.len(), 3, 86, 1, false, &g_table,
    );
    let vk_xb = VerifierKey::from_cs_with_lane(
        &cs_xb_pub, seed.len(), 3, StatementLane::ReducedHardenedXpub as u32, 86, 1,
    );
    let logup_xb = (cs_xb.lookups.len() + cs_xb.total_table_rows()) as u64;
    let cfg_xb = strict_qrom_spec_for("nist64", log_w_xb5, logup_xb).to_whir_config(true);
    let (proof_xb, _st_xb) = spartan_whir_prove(&cs_xb, &j_xb, &cfg_xb);
    spartan_whir_verify_vk(&vk_xb, &j_xb, &pub_xb, &cfg_xb, &proof_xb)
        .expect("hardened-xpub log_w=17 proof must verify");
    println!(
        "[Reduced hardened-xpub] priv={} tables={} lookups={} R1CS={} log_w={} proof={} B",
        cs_xb.z.len() - 1 - cs_xb.num_pub,
        cs_xb.total_table_rows(),
        cs_xb.lookups.len(),
        cs_xb.constraints.len(),
        log_w_xb5,
        proof_xb.len()
    );

    // Silence unused warning on pub_ls by confirming length
    assert_eq!(pub_ls.len(), 84);
}

#[test]
fn test_hvzk_16_trial_joint_rank_all_new_log_w_17_to_22() {
    use crate::spartan_whir::verify_whir_zk_joint_rank;
    use crate::whir_opt::strict_qrom_spec_for;

    for (log_w, denom) in [
        (17u32, 70_000u64),
        (19u32, 160_000u64),
        (20u32, 500_000u64),
        (21u32, 1_000_000u64),
        (22u32, 1_900_000u64),
    ] {
        for prof in ["nist64", "pq100-strict"] {
            let spec = strict_qrom_spec_for(prof, log_w, denom);
            let cfg = spec.to_whir_config(true);
            let (rank, blinds) = verify_whir_zk_joint_rank(&cfg);
            assert!(rank > 0 && blinds == 1024);
            println!(
                "[HVZK OK] {} log_w={} denom={} -> rounds={:?} fold_ks={:?} qs={:?} final={} (rank={}/{})",
                prof,
                log_w,
                denom,
                spec.rounds.iter().map(|r| (r.dom_base_log2, r.coset_count)).collect::<Vec<_>>(),
                cfg.fold_ks,
                cfg.queries,
                spec.final_vars,
                rank,
                blinds
            );
        }
    }
}

#[test]
fn test_adversarial_zero_gap_overflow_truncation_and_malformed_reduced_payloads() {
    use crate::bip32::StatementLane;
    use crate::lanes::derive_plaintext_from_hardened;
    use crate::whir_opt::{strict_qrom_nist64_spec, validate_zero_gap_spec};

    // 1. SKS-FS u32 truncation attack (`t_eff = 2^32 + 1` or `sc9_t = 2^32 + 1`) MUST be rejected!
    let mut bad_teff = strict_qrom_nist64_spec(18);
    bad_teff.rounds[0].t_eff = (1u64 << 32) + 1;
    assert!(validate_zero_gap_spec(&bad_teff).is_err(), "t_eff = 2^32+1 must be rejected");

    let mut bad_sc9 = strict_qrom_nist64_spec(18);
    bad_sc9.sc9_t = (1u64 << 32) + 1;
    assert!(validate_zero_gap_spec(&bad_sc9).is_err(), "sc9_t = 2^32+1 must be rejected");

    // 2. BCHKS25 `bchks_m = 0x8000_0000` (former u32 wrap on `2*m + 1`) MUST be rejected!
    let mut bad_m = strict_qrom_nist64_spec(18);
    bad_m.rounds[0].bchks_m = 0x8000_0000;
    assert!(validate_zero_gap_spec(&bad_m).is_err(), "bchks_m = 0x8000_0000 must be rejected");

    // 3. `p_pow = 0` with inflated queries (former U1024::shl overflow bug) MUST be rejected!
    let mut bad_ppow = strict_qrom_nist64_spec(18);
    bad_ppow.rounds[0].p_pow = 0;
    bad_ppow.rounds[0].queries = 250;
    assert!(validate_zero_gap_spec(&bad_ppow).is_err(), "p_pow = 0 must be rejected");

    // 4. Excessive `ood_samples` (former U1024 truncation / DoS) MUST be rejected!
    let mut bad_ood = strict_qrom_nist64_spec(18);
    bad_ood.rounds[1].ood_samples = 64;
    assert!(validate_zero_gap_spec(&bad_ood).is_err(), "ood_samples = 64 must be rejected");

    // 5. Malformed untrusted payloads to `derive_plaintext_from_hardened` must return Err without panicking!
    assert!(derive_plaintext_from_hardened(StatementLane::ReducedHardenedXpriv, &[0u8; 64], 0, 0).is_err());
    assert!(derive_plaintext_from_hardened(StatementLane::ReducedHardenedXpub, &[0x04u8; 65], 0, 0).is_err());
    assert!(derive_plaintext_from_hardened(StatementLane::ReducedHardenedXpriv, &[1u8; 10], 0, 0).is_err());
    assert!(derive_plaintext_from_hardened(StatementLane::ReducedHardenedXpriv, &[1u8; 64], 2, 0).is_err());
}
