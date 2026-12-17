//! Complete End-to-End `bip32-pq-zkp` Full Taproot (`m/86'/0'/0'/0/i`) R1CS + LogUp Circuit!
//!
//! Proves the EXACT `roasbeef/bip32-pq-zkp` relation bound to the exact 72-byte public journal:
//!   ∃ private (seed, path = [86', coin', acct', change, idx]) :
//!     1. `path` satisfies BIP-86 shape (`p0 = 86'`, `p1, p2` hardened, `p3 ∈ {0,1}`, `p4` unhardened)
//!     2. `C = SHA256("bip32-pq-zkp:path:v1" || 5_le32 || p0..p4_le32)` matches public `journal[40..72]`
//!     3. `(k0, c0) = HMAC-SHA512("Bitcoin seed", seed)` with `0 < k0 < n`
//!     4. 3 hardened CKDpriv steps + `P3 = k3*G` + 2 unhardened CKDpriv steps (`P4`, `P5`)
//!     5. `P_even = normalize_even_y(P5)`, `t = TaggedHash("TapTweak", x(P_even))`
//!     6. `Q = P_even + t*G` and `x(Q)` matches public `journal[8..40]`!

use crate::bip32::{derive_bip86_reference, hex_to_bytes, HARDENED};
use crate::gadget_secp256k1::{
    enforce_byte, enforce_lt_secp_n, enforce_u256_nonzero, gadget_bip32_scalar_add,
    gadget_fixed_base_mul_add, gadget_normalize_even_y_11, gadget_y_parity_11, limbs24_to_limbs32,
    register_byte_table, register_g8_table, register_u11_table, Limbs32, SecpTableIds,
};
use crate::koala::Fp;
use crate::r1cs::{ConstraintSystem, LinearComb, Var};
use crate::secp256k1::WindowedGTable8;
use crate::sha::{bitcoin_seed_hmac_midstates, taptweak_midstate};
use crate::sha_bitgkr::{
    gadget_hmac_sha512_const_key_bitgkr, gadget_hmac_sha512_key32_bitgkr,
    gadget_hmac_sha512_key32_left32_bitgkr, gadget_sha256_single_block_bitgkr,
    register_hmac_xor_table, ShaBitGkrSchedule, SHA256_IV,
};
use crate::spartan_whir::{
    auto_whir_single_config, spartan_whir_prove, spartan_whir_verify, zk_required_log_w,
    zk_required_log_w_for_deg, SpartanWhirStats,
};
use crate::whir_opt::{
    strict_qrom_nist64_224_spec, strict_qrom_nist64_spec, strict_qrom_pq100_spec, Regime,
    SecurityModel, WhirCandidate, ZeroGapProtocolSpec, LOGUP_DENOM_BOUND,
};
use std::time::Instant;

pub struct FullBip86E2EResult {
    pub st_strict_mc: SpartanWhirStats,
    pub spec_strict_mc: ZeroGapProtocolSpec,
    pub st_nist64: SpartanWhirStats,
    pub spec_nist64: ZeroGapProtocolSpec,
    pub st_nist64_224: SpartanWhirStats,
    pub spec_nist64_224: ZeroGapProtocolSpec,
    pub st_pq100: SpartanWhirStats,
    pub cand_pq100: WhirCandidate,
    pub st_cl128_j: SpartanWhirStats,
    pub cand_cl128_j: WhirCandidate,
    pub st_cl128_c: SpartanWhirStats,
    pub cand_cl128_c: WhirCandidate,
    pub build_ms: f64,
}

fn be32_to_le_limbs(be: &[Var; 32]) -> Limbs32 {
    std::array::from_fn(|i| be[31 - i])
}

fn le_limbs_to_be32(le: &Limbs32) -> [Var; 32] {
    std::array::from_fn(|i| le[31 - i])
}

fn alloc_const_byte(cs: &mut ConstraintSystem, val: u8) -> Var {
    let v = cs.alloc_witness(Fp::new(val as u32));
    cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(val as u32)));
    v
}

/// Optional BIP-341 Taproot spend-binding payload (`claim_version = 2`, 112-byte journal).
/// Binds the post-quantum STARK directly to a specific Bitcoin Taproot spend sighash,
/// preventing replay or front-running without any quantum-vulnerable Schnorr signature!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpendBindingV2 {
    pub sighash_digest: [u8; 32],
    pub sighash_type: u32,
    pub input_index: u32,
}

/// Build the complete, 100% sound R1CS + LogUp `ConstraintSystem` for Full BIP-86 Taproot (`m/86'/coin'/acct'/change/idx`)
/// supporting BOTH `roasbeef` Claim v1 (72-byte journal) AND Claim v2 BIP-341 spend binding (112-byte journal)!
pub fn build_full_bip86_r1cs_with_binding(
    seed: &[u8],
    path: &[u32; 5],
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>) {
    // Derive ground-truth public 72-byte core claim, then extend to 112 bytes for Claim v2 if bound.
    let derived = derive_bip86_reference(seed, path);
    let mut journal_core = derived.claim.to_journal_72();
    let (claim_version, claim_flags) = match spend_v2 {
        None => (1u32, 1u32),
        Some(_) => (2u32, 3u32), // bit 0: require_bip86, bit 1: bind_bip341_sighash
    };
    journal_core[0..4].copy_from_slice(&claim_version.to_le_bytes());
    journal_core[4..8].copy_from_slice(&claim_flags.to_le_bytes());

    let mut journal = Vec::with_capacity(if spend_v2.is_some() { 112 } else { 72 });
    journal.extend_from_slice(&journal_core);
    if let Some(v2) = spend_v2 {
        journal.extend_from_slice(&v2.sighash_digest);
        journal.extend_from_slice(&v2.sighash_type.to_le_bytes());
        journal.extend_from_slice(&v2.input_index.to_le_bytes());
    }

    let mut cs = ConstraintSystem::new();

    // 1. Allocate the 72 core claim bytes as PUBLIC R1CS inputs (`z[1..73]`);
    //    for Claim v2, all 112 journal bytes (including sighash_digest, sighash_type, input_index)
    //    are additionally domain-bound into the Fiat-Shamir transcript at step 0!
    let mut pub_vars = [0usize; 72];
    let mut pub_inputs_fp = Vec::with_capacity(72);
    for i in 0..72 {
        let f = Fp::new(journal_core[i] as u32);
        pub_vars[i] = cs.alloc_public(f);
        pub_inputs_fp.push(f);
    }

    // 2. Register ONLY compact lookup tables (`T_byte`, `T_u11`, `T_G8`, `T_hmac_xor` = 10,752 rows total!)
    //    All SHA-512 & SHA-256 bitwise ops run in 3-bit Virtual Bit-GKR (ZERO T_xor8/T_and8/T_u3!)
    let id_byte = register_byte_table(&mut cs);
    let id_u11 = register_u11_table(&mut cs);
    let id_g8 = register_g8_table(&mut cs, g_table);
    let secp_tids = SecpTableIds { id_byte, id_u11, id_g8 };
    let id_hmac_xor = register_hmac_xor_table(&mut cs);
    let mut sha_sched = ShaBitGkrSchedule::default();

    // 3. Allocate private witness: `seed` bytes + 5 BIP-86 path components (each 4 little-endian bytes)
    let mut seed_vars = Vec::with_capacity(seed.len());
    for &b in seed {
        let v = cs.alloc_witness(Fp::new(b as u32));
        enforce_byte(&mut cs, id_byte, v);
        seed_vars.push(v);
    }

    let mut path_le: [[Var; 4]; 5] = [[0; 4]; 5];
    for (p_idx, &comp) in path.iter().enumerate() {
        let le = comp.to_le_bytes();
        for b_i in 0..4 {
            let v = cs.alloc_witness(Fp::new(le[b_i] as u32));
            enforce_byte(&mut cs, id_byte, v);
            path_le[p_idx][b_i] = v;
        }
    }

    // 4. Enforce BIP-86 path shape (`m / 86' / coin' / account' / change / index`):
    //    - p0 == 86 | 0x80000000
    cs.enforce_eq(LinearComb::var(path_le[0][0]), LinearComb::constant(Fp::new(86)));
    cs.enforce_eq(LinearComb::var(path_le[0][1]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(path_le[0][2]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(path_le[0][3]), LinearComb::constant(Fp::new(0x80)));

    //    - p1, p2 hardened: top byte >= 128 -> `b3 - 128 ∈ [0..127]` checked via `2*(b3 - 128) ∈ [0..255]`!
    for &p_idx in &[1usize, 2usize] {
        let b3_val = cs.z[path_le[p_idx][3]].0;
        assert!(b3_val >= 128, "BIP-86 p{} must be hardened!", p_idx);
        let lo7 = cs.alloc_witness(Fp::new(b3_val - 128));
        enforce_byte(&mut cs, id_byte, lo7);
        let lo7_x2 = cs.alloc_witness(Fp::new((b3_val - 128) * 2));
        enforce_byte(&mut cs, id_byte, lo7_x2);
        cs.enforce_eq(LinearComb::scaled_var(lo7, Fp::TWO), LinearComb::var(lo7_x2));
        let mut rhs = LinearComb::var(lo7);
        rhs.add_term(0, Fp::new(128));
        cs.enforce_eq(LinearComb::var(path_le[p_idx][3]), rhs);
    }

    //    - p3 (change): `0` or `1`
    cs.enforce_bool(path_le[3][0]);
    cs.enforce_eq(LinearComb::var(path_le[3][1]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(path_le[3][2]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(path_le[3][3]), LinearComb::zero());

    //    - p4 (address index): unhardened (`b3 < 128` -> `2*b3 ∈ [0..255]`)
    let p4_b3 = cs.z[path_le[4][3]].0;
    assert!(p4_b3 < 128, "BIP-86 p4 must be unhardened!");
    let p4_b3_x2 = cs.alloc_witness(Fp::new(p4_b3 * 2));
    enforce_byte(&mut cs, id_byte, p4_b3_x2);
    cs.enforce_eq(LinearComb::scaled_var(path_le[4][3], Fp::TWO), LinearComb::var(p4_b3_x2));

    // 5. Path Commitment `C = SHA256("bip32-pq-zkp:path:v1" || 5_le32 || path_le[0..5])` (3-bit Bit-GKR!)
    let mut path_msg_opt: Vec<Option<Var>> = Vec::with_capacity(44);
    let mut path_msg_const: Vec<u8> = Vec::with_capacity(44);
    for &b in b"bip32-pq-zkp:path:v1" {
        path_msg_opt.push(None);
        path_msg_const.push(b);
    }
    for &b in &5u32.to_le_bytes() {
        path_msg_opt.push(None);
        path_msg_const.push(b);
    }
    for p_idx in 0..5 {
        for b_i in 0..4 {
            path_msg_opt.push(Some(path_le[p_idx][b_i]));
            path_msg_const.push(0);
        }
    }
    let computed_c = gadget_sha256_single_block_bitgkr(
        &mut cs, &mut sha_sched, id_byte, SHA256_IV, 0, &path_msg_opt, &path_msg_const,
    );
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(computed_c[i]), LinearComb::var(pub_vars[40 + i]));
    }

    // 6. Master Key `(k0, c0) = HMAC-SHA512("Bitcoin seed", seed)` (2 compressions via 3-bit Bit-GKR!)
    let (seed_in_mid, seed_out_mid) = bitcoin_seed_hmac_midstates();
    let i0 = gadget_hmac_sha512_const_key_bitgkr(
        &mut cs, &mut sha_sched, id_byte, seed_in_mid, seed_out_mid, &seed_vars,
    );
    let i0_l: [Var; 32] = i0[0..32].try_into().unwrap();
    let mut k = be32_to_le_limbs(&i0_l);
    let mut c: [Var; 32] = i0[32..64].try_into().unwrap();
    enforce_lt_secp_n(&mut cs, id_byte, &k);
    enforce_u256_nonzero(&mut cs, &k);

    let zero_byte = alloc_const_byte(&mut cs, 0x00);

    // 7. Three Hardened CKDpriv steps (`p0 = 86'`, `p1 = coin'`, `p2 = acct'`): 3 * 4 = 12 SHA-512 compressions!
    for p_idx in 0..3usize {
        let k_be = le_limbs_to_be32(&k);
        let mut data = Vec::with_capacity(37);
        data.push(zero_byte);
        data.extend_from_slice(&k_be);
        // BIP-32 serializes index in BIG-ENDIAN!
        data.push(path_le[p_idx][3]);
        data.push(path_le[p_idx][2]);
        data.push(path_le[p_idx][1]);
        data.push(path_le[p_idx][0]);

        let i_next = gadget_hmac_sha512_key32_bitgkr(&mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c, &data);
        let il_be: [Var; 32] = i_next[0..32].try_into().unwrap();
        let il = be32_to_le_limbs(&il_be);
        k = gadget_bip32_scalar_add(&mut cs, id_byte, &il, &k);
        c = i_next[32..64].try_into().unwrap();
    }

    // 8. Account XPub `P3 = k3 * G` (33 unconditional 11-bit affine chord additions via `T_G8`!)
    let mut cur_pub = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);

    // 9. Two Unhardened CKDpriv steps (`p3 = change`, `p4 = index`):
    //    `P4 = k4 * G` and `P5 = k5 * G` (33 chords each, saving 2 chords vs `P + il*G`, exact by BIP-32!)
    for p_idx in 3..5usize {
        let odd_v = gadget_y_parity_11(&mut cs, id_u11, cur_pub.y[0]);
        let prefix_val = 2 + cs.z[odd_v].0;
        let prefix_v = cs.alloc_witness(Fp::new(prefix_val));
        let mut pref_rhs = LinearComb::constant(Fp::TWO);
        pref_rhs.add_term(odd_v, Fp::ONE);
        cs.enforce_eq(LinearComb::var(prefix_v), pref_rhs);

        let cur_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &cur_pub.x);
        let px_be = le_limbs_to_be32(&cur_x_bytes);
        let mut data = Vec::with_capacity(37);
        data.push(prefix_v);
        data.extend_from_slice(&px_be);
        data.push(path_le[p_idx][3]);
        data.push(path_le[p_idx][2]);
        data.push(path_le[p_idx][1]);
        data.push(path_le[p_idx][0]);

        let il_be: [Var; 32] = if p_idx == 4 {
            // Micro-audit #4: final hop `p4` never uses child chain code `I_R` (words 4..7);
            // skip feed-forward & byte-unpacking on `I_R` (saves 44 priv vars, 32 T_byte lookups, 24 R1CS)!
            gadget_hmac_sha512_key32_left32_bitgkr(&mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c, &data)
        } else {
            let i_next = gadget_hmac_sha512_key32_bitgkr(&mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c, &data);
            c = i_next[32..64].try_into().unwrap();
            i_next[0..32].try_into().unwrap()
        };
        let il = be32_to_le_limbs(&il_be);
        k = gadget_bip32_scalar_add(&mut cs, id_byte, &il, &k);
        cur_pub = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);
    }

    // 10. BIP-86 Taproot Key-Path Tweak (`P_even -> t = TapTweak(x(P_even)) -> Q = P_even + t * G`)
    let p_even = gadget_normalize_even_y_11(&mut cs, id_u11, cur_pub);
    let p_even_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &p_even.x);
    let p_even_x_be = le_limbs_to_be32(&p_even_x_bytes);
    let tt_mid = taptweak_midstate();
    let tt_opt: [Option<Var>; 32] = std::array::from_fn(|i| Some(p_even_x_be[i]));
    let tt_const = [0u8; 32];
    let tweak_be = gadget_sha256_single_block_bitgkr(
        &mut cs, &mut sha_sched, id_byte, tt_mid, 64, &tt_opt, &tt_const,
    );
    let tweak_le = be32_to_le_limbs(&tweak_be);
    enforce_lt_secp_n(&mut cs, id_byte, &tweak_le);
    enforce_u256_nonzero(&mut cs, &tweak_le);

    let q_out = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, Some(p_even), &tweak_le);
    let q_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &q_out.x);
    let q_x_be = le_limbs_to_be32(&q_x_bytes);

    // 11. Bind Taproot output key `Q.x` AND version/flags (`(1,1)` for v1 or `(2,3)` for v2) to public journal!
    let ver_le = claim_version.to_le_bytes();
    let flg_le = claim_flags.to_le_bytes();
    for i in 0..4 {
        cs.enforce_eq(LinearComb::var(pub_vars[i]), LinearComb::constant(Fp::new(ver_le[i] as u32)));
        cs.enforce_eq(LinearComb::var(pub_vars[4 + i]), LinearComb::constant(Fp::new(flg_le[i] as u32)));
    }
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(q_x_be[i]), LinearComb::var(pub_vars[8 + i]));
    }

    // 12. Allocate the 7 R1CS-verified Fp HVZK blinding rows for Sumcheck A (re-randomized per proof!)
    sha_sched.allocate_blind_rows(&mut cs, None);
    cs.sha_bitgkr = sha_sched;

    (cs, journal, pub_inputs_fp)
}

/// Build the complete R1CS + LogUp `ConstraintSystem` for exact `roasbeef` Claim v1 (72-byte journal).
pub fn build_full_bip86_r1cs(
    seed: &[u8],
    path: &[u32; 5],
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, [u8; 72], Vec<Fp>) {
    let (cs, j_vec, pub_fp) = build_full_bip86_r1cs_with_binding(seed, path, None, g_table);
    let journal_72: [u8; 72] = j_vec.try_into().unwrap();
    (cs, journal_72, pub_fp)
}

/// Build ONLY the public R1CS + LogUp circuit structure for an independent verifier
/// (NEVER touches any real seed or path — uses fixed dummy placeholders for `seed_len` & `claim_version`!).
pub fn build_verifier_bip86_circuit_structure(
    seed_len: usize,
    claim_version: u32,
    g_table: &WindowedGTable8,
) -> ConstraintSystem {
    assert!((16..=64).contains(&seed_len), "BIP-32 seed length must be in 16..=64 bytes");
    let dummy_seed = vec![0x11u8; seed_len];
    let dummy_path = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, 0];
    let dummy_v2 = SpendBindingV2 {
        sighash_digest: [0u8; 32],
        sighash_type: 0,
        input_index: 0,
    };
    let spend_opt = if claim_version == 2 { Some(&dummy_v2) } else { None };
    let (cs, _, _) = build_full_bip86_r1cs_with_binding(&dummy_seed, &dummy_path, spend_opt, g_table);
    cs
}

/// Build, check, prove, independently verify, and forgery-test the COMPLETE End-to-End
/// `roasbeef/bip32-pq-zkp` Full Taproot (`m/86'/0'/0'/0/0`) Spartan-WHIR + Batch-6 LogUp + Batched-2 WHIR proof!
pub fn run_full_bip86_e2e_benchmark(
    g_table: &WindowedGTable8,
    hw_sha256_mhps: f64,
    full_pow: bool,
) -> FullBip86E2EResult {
    // 1. Exact `roasbeef/bip32-pq-zkp` canonical vector (`000102030405060708090a0b0c0d0e0f`, `m/86'/0'/0'/0/0`)
    let roasbeef_seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let path0 = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, 0];

    let t_build = Instant::now();
    let (cs, journal_72, pub_inputs) = build_full_bip86_r1cs(&roasbeef_seed, &path0, g_table);
    let build_ms = t_build.elapsed().as_secs_f64() * 1000.0;

    let log_w = zk_required_log_w(&cs);
    let log_w_fp6 = zk_required_log_w_for_deg(&cs, 6);
    debug_assert_eq!(log_w, 18, "3-bit SHA Bit-GKR + 3.125% subcube HVZK MUST fit in log_w = 18!");
    debug_assert_eq!(log_w_fp6, 18, "Mixed-Field Fp6+Fp7 HVZK MUST also fit in log_w = 18!");
    assert!(
        (cs.lookups.len() + cs.total_table_rows()) as u64 <= LOGUP_DENOM_BOUND,
        "circuit LogUp denominator {} exceeded Lean-certified LOGUP_DENOM_BOUND {}",
        cs.lookups.len() + cs.total_table_rows(),
        LOGUP_DENOM_BOUND
    );

    let cap = if full_pow { None } else { Some(14) };
    let fast_sks = !full_pow;

    // Strict QROM Profile 1: 100-bit Unbounded-Depth Zero-Gap Explicit BCHKS25 (Mixed Fp6+Fp7, SKS-FS K=16, H_23 Multi-Coset, 256b)!
    let spec_strict_mc = strict_qrom_pq100_spec(log_w_fp6);
    let cfg_strict_mc = spec_strict_mc.to_whir_config(fast_sks);
    let (proof_strict, mut st_strict_mc) = spartan_whir_prove(&cs, &journal_72, &cfg_strict_mc);
    let t_vstrict = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_strict_mc, &proof_strict)
        .expect("COMPLETE END-TO-END BIP-86 STRICT-QROM Fp6+Fp7 PROOF MUST VERIFY!");
    st_strict_mc.verify_ms = t_vstrict.elapsed().as_secs_f64() * 1000.0;
    // Tamper test on Mixed-Field Fp6+Fp7 proof
    let mut bad_strict = proof_strict.clone();
    let mid_s = bad_strict.len() / 2;
    bad_strict[mid_s] ^= 0x01;
    assert!(
        spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_strict_mc, &bad_strict).is_err(),
        "MUST reject tampered Strict-QROM Fp6+Fp7 proof!"
    );

    // Strict QROM Profile 2: 100-bit NIST MAXDEPTH=2^64 Zero-Gap Explicit BCHKS25 (Mixed Fp5+Fp6, SKS-FS K=1, H_23, 256b, S<=2^88)!
    let spec_nist64 = strict_qrom_nist64_spec(log_w);
    let cfg_nist64 = spec_nist64.to_whir_config(fast_sks);
    let (proof_nist64, mut st_nist64) = spartan_whir_prove(&cs, &journal_72, &cfg_nist64);
    let t_vnist = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_nist64, &proof_nist64)
        .expect("COMPLETE END-TO-END BIP-86 NIST64 Fp5+Fp6 PROOF MUST VERIFY!");
    st_nist64.verify_ms = t_vnist.elapsed().as_secs_f64() * 1000.0;

    // Strict QROM Profile 3: 100-bit NIST MAXDEPTH=2^64 Zero-Gap Explicit BCHKS25 (Mixed Fp5+Fp6, SKS-FS K=1, H_23, 224b, S<=2^56)!
    let spec_nist64_224 = strict_qrom_nist64_224_spec(log_w);
    let cfg_nist64_224 = spec_nist64_224.to_whir_config(fast_sks);
    let (proof_nist224, mut st_nist64_224) = spartan_whir_prove(&cs, &journal_72, &cfg_nist64_224);
    let t_vnist224 = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_nist64_224, &proof_nist224)
        .expect("COMPLETE END-TO-END BIP-86 NIST64-224 Fp5+Fp6 PROOF MUST VERIFY!");
    st_nist64_224.verify_ms = t_vnist224.elapsed().as_secs_f64() * 1000.0;

    // Legacy Profile 4: 100-bit Joint-Grover QROM STIR Provable Johnson over Fp5 (full 256-bit SHA-256!)
    let (cfg_pq, cand_pq100) = auto_whir_single_config(
        "bip86-e2e-pq100", log_w, Regime::JohnsonBound, SecurityModel::QuantumQROM, 100, 32, hw_sha256_mhps, 2400.0, cap,
    );
    let (proof_pq, mut st_pq100) = spartan_whir_prove(&cs, &journal_72, &cfg_pq);
    let t_vpq = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_pq, &proof_pq)
        .expect("COMPLETE END-TO-END BIP-86 PQ-QROM PROOF MUST VERIFY!");
    st_pq100.verify_ms = t_vpq.elapsed().as_secs_f64() * 1000.0;

    // Adversarial End-to-End Forgery Tests (4/4 MUST REJECT!)
    // 1. Forged Taproot Output Key K
    let mut forged_pub_k = pub_inputs.clone();
    forged_pub_k[8] = Fp::new(forged_pub_k[8].0 ^ 1);
    let mut forged_j_k = journal_72;
    forged_j_k[8] ^= 1;
    assert!(
        spartan_whir_verify(&cs, &forged_j_k, &forged_pub_k, &cfg_pq, &proof_pq).is_err(),
        "MUST reject forged Taproot output key!"
    );
    // 2. Forged Path Commitment C
    let mut forged_pub_c = pub_inputs.clone();
    forged_pub_c[40] = Fp::new(forged_pub_c[40].0 ^ 1);
    let mut forged_j_c = journal_72;
    forged_j_c[40] ^= 1;
    assert!(
        spartan_whir_verify(&cs, &forged_j_c, &forged_pub_c, &cfg_pq, &proof_pq).is_err(),
        "MUST reject forged path commitment!"
    );
    // 3. Tampered LogUp-GKR / sumcheck bytes
    let mut bad_sc = proof_pq.clone();
    bad_sc[100] ^= 0x01;
    assert!(
        spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_pq, &bad_sc).is_err(),
        "MUST reject tampered end-to-end LogUp-GKR/sumcheck!"
    );
    // 4. Tampered WHIR opening proof bytes (Merkle/leaf tail)
    let mut bad_whir = proof_pq.clone();
    let tail_pos = bad_whir.len() - 64;
    bad_whir[tail_pos] ^= 0x40;
    assert!(
        spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_pq, &bad_whir).is_err(),
        "MUST reject tampered WHIR opening!"
    );

    // Profile 2: Classical 128-bit Provable Johnson over Fp5 (full 256-bit SHA-256!)
    let (cfg_cl_j, cand_cl128_j) = auto_whir_single_config(
        "bip86-e2e-cl128-j", log_w, Regime::JohnsonBound, SecurityModel::ClassicalROM, 128, 32, hw_sha256_mhps, 2400.0, cap,
    );
    let (proof_cl_j, mut st_cl128_j) = spartan_whir_prove(&cs, &journal_72, &cfg_cl_j);
    let t_vclj = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_cl_j, &proof_cl_j)
        .expect("COMPLETE END-TO-END BIP-86 CLASSICAL 128b JOHNSON PROOF MUST VERIFY!");
    st_cl128_j.verify_ms = t_vclj.elapsed().as_secs_f64() * 1000.0;

    // Profile 3: Classical 128-bit Capacity over Fp5 (192-bit SHA-256)
    let (cfg_cap, cand_cl128_c) = auto_whir_single_config(
        "bip86-e2e-cap128", log_w, Regime::CapacityBound, SecurityModel::ClassicalROM, 128, 24, hw_sha256_mhps, 2400.0, cap,
    );
    let (proof_cap, mut st_cl128_c) = spartan_whir_prove(&cs, &journal_72, &cfg_cap);
    let t_vcap = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_cap, &proof_cap)
        .expect("COMPLETE END-TO-END BIP-86 CAPACITY PROOF MUST VERIFY!");
    st_cl128_c.verify_ms = t_vcap.elapsed().as_secs_f64() * 1000.0;

    // Verify the BIP-86 64-byte mnemonic vector (`abandon ... about`, `m/86'/0'/0'/0/0`) satisfies ALL constraints!
    let bip86_seed = hex_to_bytes(
        "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
         a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
    );
    let (cs_b86, _, _) = build_full_bip86_r1cs(&bip86_seed, &path0, g_table);
    cs_b86.check_and_build_multiplicities().expect("BIP-86 64B seed circuit must pass!");

    // Independent-verifier witness-oblivious check: verify `proof_pq` using ONLY dummy verifier circuit!
    let verifier_cs = build_verifier_bip86_circuit_structure(roasbeef_seed.len(), 1, g_table);
    spartan_whir_verify(&verifier_cs, &journal_72, &pub_inputs, &cfg_pq, &proof_pq)
        .expect("Witness-oblivious verifier circuit MUST verify honest proof!");

    // Verify Claim v2 BIP-341 Spend Binding (`sighash_digest` + `sighash_type` + `input_index`)!
    let v2_bind = SpendBindingV2 {
        sighash_digest: [0xA5u8; 32],
        sighash_type: 0x00, // BIP-341 SIGHASH_DEFAULT
        input_index: 0,
    };
    let (cs_v2, journal_v2, pub_v2) =
        build_full_bip86_r1cs_with_binding(&roasbeef_seed, &path0, Some(&v2_bind), g_table);
    let (proof_v2, _) = spartan_whir_prove(&cs_v2, &journal_v2, &cfg_pq);
    let verifier_cs_v2 = build_verifier_bip86_circuit_structure(roasbeef_seed.len(), 2, g_table);
    spartan_whir_verify(&verifier_cs_v2, &journal_v2, &pub_v2, &cfg_pq, &proof_v2)
        .expect("Claim v2 BIP-341 spend-bound proof MUST verify!");
    // Forged sighash MUST be rejected!
    let mut forged_v2_j = journal_v2.clone();
    forged_v2_j[72] ^= 0x01;
    assert!(
        spartan_whir_verify(&verifier_cs_v2, &forged_v2_j, &pub_v2, &cfg_pq, &proof_v2).is_err(),
        "Claim v2 MUST reject forged BIP-341 sighash!"
    );

    FullBip86E2EResult {
        st_strict_mc,
        spec_strict_mc,
        st_nist64,
        spec_nist64,
        st_nist64_224,
        spec_nist64_224,
        st_pq100,
        cand_pq100,
        st_cl128_j,
        cand_cl128_j,
        st_cl128_c,
        cand_cl128_c,
        build_ms,
    }
}
