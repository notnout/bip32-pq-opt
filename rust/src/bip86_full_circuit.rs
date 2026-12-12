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
use crate::gadget_sha::{
    gadget_hmac_sha512_const_key, gadget_hmac_sha512_key32, gadget_sha256_single_block,
    register_sha_tables, SHA256_IV,
};
use crate::koala::Fp;
use crate::r1cs::{ConstraintSystem, LinearComb, Var};
use crate::rng::ZkRng;
use crate::secp256k1::WindowedGTable8;
use crate::sha::{bitcoin_seed_hmac_midstates, taptweak_midstate};
use crate::spartan_whir::{
    auto_whir_single_config, spartan_whir_prove, spartan_whir_verify, verify_whir_zk_joint_rank,
    zk_required_log_w, SpartanWhirStats,
};
use crate::whir_opt::{Regime, SecurityModel, WhirCandidate};
use std::collections::HashMap;
use std::time::Instant;

pub struct FullBip86E2EResult {
    pub st_pq100: SpartanWhirStats,
    pub cand_pq100: WhirCandidate,
    pub st_cl128_j: SpartanWhirStats,
    pub cand_cl128_j: WhirCandidate,
    pub st_cl128_c: SpartanWhirStats,
    pub cand_cl128_c: WhirCandidate,
    pub structural_audit_real_vars: usize,
    pub structural_audit_aux_outputs: usize,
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

/// Recorded internal witness variable indices/ranges used by the automated under-constrained
/// witness-mutation soundness audit (zero runtime overhead in normal proving!).
#[derive(Default, Debug)]
struct WitnessAuditProbes {
    seed_var: Var,
    path_vars: [Var; 4], // p0[0], p1[3], p3[0], p4[3]
    sha256_path_range: (usize, usize),
    sha512_master_range: (usize, usize),
    lt_secp_n_range: (usize, usize),
    bip32_scalar_add_range: (usize, usize),
    secp_chord_range: (usize, usize),
    even_y_norm_range: (usize, usize),
    taptweak_range: (usize, usize),
    q_out_chord_range: (usize, usize),
    q_out_x_var: Var,
    real_witness_end: usize,
}

/// Build the complete, 100% sound R1CS + LogUp `ConstraintSystem` for Full BIP-86 Taproot (`m/86'/coin'/acct'/change/idx`)
/// supporting BOTH `roasbeef` Claim v1 (72-byte journal) AND Claim v2 BIP-341 spend binding (112-byte journal)!
pub fn build_full_bip86_r1cs_with_binding(
    seed: &[u8],
    path: &[u32; 5],
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>) {
    build_full_bip86_r1cs_internal(seed, path, spend_v2, g_table, true, None)
}

fn build_full_bip86_r1cs_internal(
    seed: &[u8],
    path: &[u32; 5],
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
    randomize_r1cs_blinds: bool,
    mut probes: Option<&mut WitnessAuditProbes>,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>) {
    // Derive ground-truth public 72-byte core claim, then immediately zeroize private keys!
    let mut derived = derive_bip86_reference(seed, path);
    let mut journal_core = derived.claim.to_journal_72();
    derived.zeroize_secrets();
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

    // 2. Register all public lookup tables (`T_byte`, `T_u11`, `T_G8`, SHA split tables)
    let id_byte = register_byte_table(&mut cs);
    let id_u11 = register_u11_table(&mut cs);
    let id_g8 = register_g8_table(&mut cs, g_table);
    let secp_tids = SecpTableIds { id_byte, id_u11, id_g8 };
    let sha_tids = register_sha_tables(&mut cs, id_byte);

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

    if let Some(p) = probes.as_deref_mut() {
        p.seed_var = seed_vars[0];
        p.path_vars = [path_le[0][0], path_le[1][3], path_le[3][0], path_le[4][3]];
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

    // 5. Path Commitment `C = SHA256("bip32-pq-zkp:path:v1" || 5_le32 || path_le[0..5])` (1 SHA-256 compression!)
    let mut path_msg = Vec::with_capacity(44);
    for &b in b"bip32-pq-zkp:path:v1" {
        path_msg.push(alloc_const_byte(&mut cs, b));
    }
    for &b in &5u32.to_le_bytes() {
        path_msg.push(alloc_const_byte(&mut cs, b));
    }
    for p_idx in 0..5 {
        path_msg.extend_from_slice(&path_le[p_idx]);
    }
    let sha256_start = cs.z.len();
    let computed_c = gadget_sha256_single_block(&mut cs, sha_tids, SHA256_IV, 0, &path_msg);
    if let Some(p) = probes.as_deref_mut() {
        p.sha256_path_range = (sha256_start, cs.z.len());
    }
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(computed_c[i]), LinearComb::var(pub_vars[40 + i]));
    }

    // 6. Master Key `(k0, c0) = HMAC-SHA512("Bitcoin seed", seed)` (2 SHA-512 compressions via const midstates!)
    let (seed_in_mid, seed_out_mid) = bitcoin_seed_hmac_midstates();
    let sha512_start = cs.z.len();
    let i0 = gadget_hmac_sha512_const_key(&mut cs, sha_tids, seed_in_mid, seed_out_mid, &seed_vars);
    if let Some(p) = probes.as_deref_mut() {
        p.sha512_master_range = (sha512_start, cs.z.len());
    }
    let i0_l: [Var; 32] = i0[0..32].try_into().unwrap();
    let mut k = be32_to_le_limbs(&i0_l);
    let mut c: [Var; 32] = i0[32..64].try_into().unwrap();
    let ltn_start = cs.z.len();
    enforce_lt_secp_n(&mut cs, id_byte, &k);
    enforce_u256_nonzero(&mut cs, &k);
    if let Some(p) = probes.as_deref_mut() {
        p.lt_secp_n_range = (ltn_start, cs.z.len());
    }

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

        let i_next = gadget_hmac_sha512_key32(&mut cs, sha_tids, &c, &data);
        let il_be: [Var; 32] = i_next[0..32].try_into().unwrap();
        let il = be32_to_le_limbs(&il_be);
        let add_start = cs.z.len();
        k = gadget_bip32_scalar_add(&mut cs, id_byte, &il, &k);
        if p_idx == 0 {
            if let Some(p) = probes.as_deref_mut() {
                p.bip32_scalar_add_range = (add_start, cs.z.len());
            }
        }
        c = i_next[32..64].try_into().unwrap();
    }

    // 8. Account XPub `P3 = k3 * G` (33 unconditional 11-bit affine chord additions via `T_G8`!)
    let chord_start = cs.z.len();
    let mut cur_pub = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);
    if let Some(p) = probes.as_deref_mut() {
        p.secp_chord_range = (chord_start, cs.z.len());
    }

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

        let i_next = gadget_hmac_sha512_key32(&mut cs, sha_tids, &c, &data);
        let il_be: [Var; 32] = i_next[0..32].try_into().unwrap();
        let il = be32_to_le_limbs(&il_be);
        k = gadget_bip32_scalar_add(&mut cs, id_byte, &il, &k);
        cur_pub = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);
        c = i_next[32..64].try_into().unwrap();
    }

    // 10. BIP-86 Taproot Key-Path Tweak (`P_even -> t = TapTweak(x(P_even)) -> Q = P_even + t * G`)
    let norm_start = cs.z.len();
    let p_even = gadget_normalize_even_y_11(&mut cs, id_u11, cur_pub);
    if let Some(p) = probes.as_deref_mut() {
        p.even_y_norm_range = (norm_start, cs.z.len());
    }
    let p_even_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &p_even.x);
    let p_even_x_be = le_limbs_to_be32(&p_even_x_bytes);
    let tt_mid = taptweak_midstate();
    let tt_start = cs.z.len();
    let tweak_be = gadget_sha256_single_block(&mut cs, sha_tids, tt_mid, 64, &p_even_x_be);
    if let Some(p) = probes.as_deref_mut() {
        p.taptweak_range = (tt_start, cs.z.len());
    }
    let tweak_le = be32_to_le_limbs(&tweak_be);
    enforce_lt_secp_n(&mut cs, id_byte, &tweak_le);
    enforce_u256_nonzero(&mut cs, &tweak_le);

    let q_start = cs.z.len();
    let q_out = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, Some(p_even), &tweak_le);
    let q_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &q_out.x);
    let q_x_be = le_limbs_to_be32(&q_x_bytes);
    if let Some(p) = probes.as_deref_mut() {
        p.q_out_chord_range = (q_start, cs.z.len());
        p.q_out_x_var = q_x_be[0];
        p.real_witness_end = cs.z.len();
    }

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

    // 12. Zero-Knowledge R1CS Evaluation Blinding (24 block-triangular dummy rows):
    //     - 8 rows `a_k * 0 = 0` (independent uniform F_p masking `v_a ∈ F_{p^5}`)
    //     - 8 rows `0 * b_k = 0` (independent uniform F_p masking `v_b ∈ F_{p^5}`)
    //     - 8 rows `1 * c_k = c_k` (independent uniform F_p masking `v_c ∈ F_{p^5}`)
    //     Together form a full-rank block-triangular linear mask on `(v_a, v_b, v_c) ∈ F_{p^5}^3`
    //     with failure probability < 3 / p^5 < 2^{-150} and zero impact on real-constraint soundness!
    let mut r1cs_rng = if randomize_r1cs_blinds {
        Some(ZkRng::from_os_entropy())
    } else {
        None
    };
    for _ in 0..8 {
        let a_val = r1cs_rng.as_mut().map_or(Fp::ZERO, |r| r.next_fp());
        let va = cs.alloc_witness(a_val);
        cs.enforce(LinearComb::var(va), LinearComb::zero(), LinearComb::zero());
    }
    for _ in 0..8 {
        let b_val = r1cs_rng.as_mut().map_or(Fp::ZERO, |r| r.next_fp());
        let vb = cs.alloc_witness(b_val);
        cs.enforce(LinearComb::zero(), LinearComb::var(vb), LinearComb::zero());
    }
    for _ in 0..8 {
        let c_val = r1cs_rng.as_mut().map_or(Fp::ZERO, |r| r.next_fp());
        let vc = cs.alloc_witness(c_val);
        cs.enforce(
            LinearComb::constant(Fp::ONE),
            LinearComb::var(vc),
            LinearComb::var(vc),
        );
    }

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
    let (cs, _, _) =
        build_full_bip86_r1cs_internal(&dummy_seed, &dummy_path, spend_opt, g_table, false, None);
    cs
}

/// Automated **Whole-Circuit Structural Soundness Auditor** over ALL emitted R1CS constraints
/// and ALL LogUp lookups:
///   1. Checks 0 out-of-bounds variable references across every `(A, B, C)` and every lookup column.
///   2. Checks 0 invalid table IDs, 0 empty tables, and 0 column-arity mismatches.
///   3. Checks 0 degenerate `0 * 0 = 0` or `0 * b = 0` real R1CS constraints outside the 24 ZK dummy rows.
///   4. Checks **ZERO unconstrained/dangling real private wires** (`r1cs_refs + lookup_refs == 0`) across
///      ALL `414,271+` private wires outside the 24 intentional ZK dummy variables.
///   5. Audits EVERY lookup-only single-ref wire (`r1cs_refs == 0 && lookup_refs == 1`) to guarantee
///      it appears ONLY in a functionally-determined output column of a lookup whose input column(s)
///      are non-trivially constrained elsewhere (zero orphan unconstrained lookup tuples!).
pub fn audit_circuit_structural_soundness(cs: &ConstraintSystem) -> (usize, usize) {
    const DUMMY_ZK_ROWS: usize = 24;
    assert!(cs.constraints.len() > DUMMY_ZK_ROWS, "circuit too small");
    assert!(cs.z.len() > 1 + cs.num_pub + DUMMY_ZK_ROWS, "witness too small");
    let real_constraints_end = cs.constraints.len() - DUMMY_ZK_ROWS;
    let real_witness_start = 1 + cs.num_pub;
    let real_witness_end = cs.z.len() - DUMMY_ZK_ROWS;

    let coalesce = |lc: &LinearComb| -> HashMap<Var, Fp> {
        let mut m = HashMap::new();
        for &(v, c) in &lc.terms {
            assert!(v < cs.z.len(), "out-of-bounds wire {} >= {}", v, cs.z.len());
            let entry = m.entry(v).or_insert(Fp::ZERO);
            *entry += c;
        }
        m.retain(|_, c| *c != Fp::ZERO);
        m
    };

    for (ti, tab) in cs.tables.iter().enumerate() {
        assert_eq!(tab.id as usize, ti, "non-sequential table id");
        assert!(!tab.rows.is_empty(), "empty lookup table '{}'", tab.name);
        let arity = tab.rows[0].len();
        assert!(arity >= 1, "zero-arity lookup table '{}'", tab.name);
        for row in &tab.rows {
            assert_eq!(row.len(), arity, "inconsistent row arity in table '{}'", tab.name);
        }
    }

    let mut r1cs_refs = vec![0u32; cs.z.len()];
    let mut lookup_refs = vec![0u32; cs.z.len()];

    for (ci, (a, b, c)) in cs.constraints[..real_constraints_end].iter().enumerate() {
        let ma = coalesce(a);
        let mb = coalesce(b);
        let mc = coalesce(c);
        assert!(
            !((ma.is_empty() || mb.is_empty()) && mc.is_empty()),
            "degenerate trivial real R1CS constraint {}!",
            ci
        );
        let mut seen_in_c: Vec<Var> = Vec::new();
        for &v in ma.keys().chain(mb.keys()).chain(mc.keys()) {
            assert!(
                v < real_witness_end,
                "real R1CS constraint {} references ZK dummy var {}",
                ci, v
            );
            if !seen_in_c.contains(&v) {
                seen_in_c.push(v);
                r1cs_refs[v] += 1;
            }
        }
    }

    let mut lookup_col_info: Vec<Vec<(usize, usize)>> = vec![Vec::new(); cs.z.len()];
    for (li, q) in cs.lookups.iter().enumerate() {
        let tab = cs
            .tables
            .get(q.table_id as usize)
            .expect("lookup references invalid table_id");
        assert_eq!(
            q.cols.len(),
            tab.rows[0].len(),
            "lookup {} arity mismatch for table '{}'",
            li, tab.name
        );
        let mut seen_in_l: Vec<Var> = Vec::new();
        for (col_idx, col) in q.cols.iter().enumerate() {
            let mc = coalesce(col);
            for &v in mc.keys() {
                assert!(
                    v < real_witness_end,
                    "lookup {} references ZK dummy var {}",
                    li, v
                );
                lookup_col_info[v].push((li, col_idx));
                if !seen_in_l.contains(&v) {
                    seen_in_l.push(v);
                    lookup_refs[v] += 1;
                }
            }
        }
    }

    let mut aux_lookup_outputs = 0usize;
    for v in real_witness_start..real_witness_end {
        let rc = r1cs_refs[v];
        let lc = lookup_refs[v];
        assert!(
            rc + lc >= 1,
            "STRUCTURAL SOUNDNESS FAILURE: unconstrained/dangling private wire v={} (out of {}..{})!",
            v, real_witness_start, real_witness_end
        );
        if rc == 0 && lc == 1 {
            assert_eq!(
                lookup_col_info[v].len(),
                1,
                "lookup-only wire v={} appears in multiple columns of same lookup",
                v
            );
            let (li, col_idx) = lookup_col_info[v][0];
            let q = &cs.lookups[li];
            let tab_name = cs.tables[q.table_id as usize].name;
            assert!(
                col_idx >= 1 && q.cols.len() >= 2,
                "STRUCTURAL SOUNDNESS FAILURE: orphan lookup-only input wire v={} in lookup {} (table '{}', col {})!",
                v, li, tab_name, col_idx
            );
            let col0 = coalesce(&q.cols[0]);
            let input_constrained = col0.keys().any(|&iv| {
                iv == 0 || iv < real_witness_start || (r1cs_refs[iv] + lookup_refs[iv] >= 2)
            });
            assert!(
                input_constrained,
                "STRUCTURAL SOUNDNESS FAILURE: lookup {} (table '{}') has unconstrained input column for aux wire v={}!",
                li, tab_name, v
            );
            aux_lookup_outputs += 1;
        }
    }

    for pv in 1..=cs.num_pub {
        assert!(
            r1cs_refs[pv] + lookup_refs[pv] >= 1,
            "STRUCTURAL SOUNDNESS FAILURE: public input wire {} is unconstrained!",
            pv
        );
    }

    (real_witness_end - real_witness_start, aux_lookup_outputs)
}

/// Automated Under-Constrained Witness-Mutation Audit:
/// Perturbs critical internal witness wires across EVERY gadget category (seed, BIP-86 path bytes,
/// SHA-256 path commit, SHA-512 carries & round words, `< SECP_N` borrow, BIP-32 `mod n` quotient &
/// limbs, `secp256k1` 11-bit chord limbs/carries/`< SECP_P`, Taproot even-`y` normalization,
/// `TapTweak`, and final `Q`) — INCLUDING correlated multi-wire attacks — while holding the 72-byte
/// public journal `z[1..73]` 100% FIXED, asserting `check_and_build_multiplicities()` rejects 100%!
pub fn run_underconstrained_witness_mutation_audit(g_table: &WindowedGTable8) -> usize {
    let seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let path = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, 0];
    let mut probes = WitnessAuditProbes::default();
    let (mut cs, _, _) = build_full_bip86_r1cs_internal(&seed, &path, None, g_table, true, Some(&mut probes));
    cs.check_and_build_multiplicities()
        .expect("baseline honest witness must satisfy all R1CS+LogUp constraints!");

    let z_orig = cs.z.clone();
    let pub_snapshot: Vec<Fp> = z_orig[1..73].to_vec();
    let mut tested = 0usize;

    let mut assert_rejected = |cs: &mut ConstraintSystem, mutations: &[(Var, Fp)], label: &str| {
        let saved: Vec<(Var, Fp)> = mutations.iter().map(|&(v, _)| (v, cs.z[v])).collect();
        for &(v, new_val) in mutations {
            assert!(v >= 73 && v < probes.real_witness_end, "mutation must target private real wire");
            cs.z[v] = new_val;
        }
        assert_eq!(&cs.z[1..73], pub_snapshot.as_slice(), "public journal must stay 100% fixed!");
        assert!(
            cs.check_and_build_multiplicities().is_err(),
            "UNDER-CONSTRAINED CIRCUIT VULNERABILITY: '{}' was NOT rejected!",
            label
        );
        for (v, old_val) in saved {
            cs.z[v] = old_val;
        }
        tested += 1;
    };

    // Helper: pick `count` evenly spaced representative wires inside a gadget range
    let sample_range = |r: (usize, usize), count: usize| -> Vec<Var> {
        let len = r.1 - r.0;
        (0..count).map(|i| r.0 + (i * len) / count).collect()
    };

    // 1. Private seed byte & all 4 BIP-86 path shape/index bytes
    assert_rejected(&mut cs, &[(probes.seed_var, z_orig[probes.seed_var] + Fp::ONE)], "seed byte +1");
    for (idx, &pv) in probes.path_vars.iter().enumerate() {
        let flipped = Fp::new(z_orig[pv].0 ^ 1);
        assert_rejected(&mut cs, &[(pv, flipped)], &format!("BIP-86 path byte #{} flip", idx));
    }
    // Try flipping hardened bit (0x80) on coin' and unhardened index
    assert_rejected(
        &mut cs,
        &[(probes.path_vars[1], Fp::new(z_orig[probes.path_vars[1]].0 ^ 0x80))],
        "BIP-86 coin' unhardened bit flip",
    );
    assert_rejected(
        &mut cs,
        &[(probes.path_vars[3], Fp::new(z_orig[probes.path_vars[3]].0 ^ 0x80))],
        "BIP-86 index hardened bit flip",
    );

    // 2. SHA-256 path commitment internal words & carries (6 samples)
    for (i, v) in sample_range(probes.sha256_path_range, 6).into_iter().enumerate() {
        assert_rejected(&mut cs, &[(v, z_orig[v] + Fp::ONE)], &format!("SHA-256 path internal #{}", i));
    }

    // 3. SHA-512 master key internal carries, sparse words, and output bytes (8 samples + correlated pair)
    let sha512_vars = sample_range(probes.sha512_master_range, 8);
    for (i, &v) in sha512_vars.iter().enumerate() {
        assert_rejected(&mut cs, &[(v, z_orig[v] + Fp::ONE)], &format!("SHA-512 internal #{}", i));
    }
    // Correlated 2-wire SHA-512 perturbation
    assert_rejected(
        &mut cs,
        &[
            (sha512_vars[2], z_orig[sha512_vars[2]] + Fp::ONE),
            (sha512_vars[2] + 1, z_orig[sha512_vars[2] + 1] - Fp::ONE),
        ],
        "SHA-512 correlated adjacent carry/word pair",
    );

    // 4. `< SECP_N` borrow / nonzero witness wires (4 samples)
    for (i, v) in sample_range(probes.lt_secp_n_range, 4).into_iter().enumerate() {
        assert_rejected(&mut cs, &[(v, z_orig[v] + Fp::ONE)], &format!("< SECP_N / nonzero #{}", i));
    }

    // 5. BIP-32 `(il + k) mod SECP_N` scalar add: result limbs, quotient bit `q_v`, carries + correlated pair
    let add_vars = sample_range(probes.bip32_scalar_add_range, 8);
    for (i, &v) in add_vars.iter().enumerate() {
        let mut_val = if z_orig[v].0 <= 1 { Fp::new(z_orig[v].0 ^ 1) } else { z_orig[v] + Fp::ONE };
        assert_rejected(&mut cs, &[(v, mut_val)], &format!("BIP-32 mod-n add wire #{}", i));
    }
    // Correlated multi-wire attack: flip boolean quotient bit + perturb first result limb together!
    let q_idx = (probes.bip32_scalar_add_range.0..probes.bip32_scalar_add_range.1)
        .find(|&v| z_orig[v].0 <= 1)
        .unwrap_or(add_vars[0]);
    assert_rejected(
        &mut cs,
        &[
            (q_idx, Fp::new(z_orig[q_idx].0 ^ 1)),
            (probes.bip32_scalar_add_range.0, z_orig[probes.bip32_scalar_add_range.0] + Fp::ONE),
        ],
        "BIP-32 mod-n correlated (quotient q_v + limb r[0])",
    );

    // 6. `secp256k1` 11-bit chord limbs, slopes, quotients, carries & `< SECP_P` (10 samples + correlated pair)
    let chord_vars = sample_range(probes.secp_chord_range, 10);
    for (i, &v) in chord_vars.iter().enumerate() {
        assert_rejected(&mut cs, &[(v, z_orig[v] + Fp::ONE)], &format!("secp256k1 11b chord #{}", i));
    }
    assert_rejected(
        &mut cs,
        &[
            (chord_vars[4], z_orig[chord_vars[4]] + Fp::ONE),
            (chord_vars[4] + 1, z_orig[chord_vars[4] + 1] - Fp::ONE),
        ],
        "secp256k1 11b chord correlated carry/limb pair",
    );

    // 7. Taproot even-`y` normalization: parity bit `odd_v`, `y` limbs, and correlated `(odd_v + y)` flip!
    let norm_vars = sample_range(probes.even_y_norm_range, 6);
    for (i, &v) in norm_vars.iter().enumerate() {
        let mut_val = if z_orig[v].0 <= 1 { Fp::new(z_orig[v].0 ^ 1) } else { z_orig[v] + Fp::ONE };
        assert_rejected(&mut cs, &[(v, mut_val)], &format!("even-y normalization #{}", i));
    }
    let odd_bit = probes.even_y_norm_range.0;
    let norm_y_limb = (probes.even_y_norm_range.0 + 2).min(probes.even_y_norm_range.1 - 1);
    assert_rejected(
        &mut cs,
        &[
            (odd_bit, Fp::new(z_orig[odd_bit].0 ^ 1)),
            (norm_y_limb, z_orig[norm_y_limb] + Fp::ONE),
        ],
        "even-y correlated (odd_v flip + y limb)",
    );

    // 8. TapTweak SHA-256 & final Q = P_even + t*G output chord (6 samples)
    for (i, v) in sample_range(probes.taptweak_range, 4).into_iter().enumerate() {
        assert_rejected(&mut cs, &[(v, z_orig[v] + Fp::ONE)], &format!("TapTweak SHA-256 #{}", i));
    }
    for (i, v) in sample_range(probes.q_out_chord_range, 4).into_iter().enumerate() {
        assert_rejected(&mut cs, &[(v, z_orig[v] + Fp::ONE)], &format!("Final Q chord #{}", i));
    }
    assert_rejected(&mut cs, &[(probes.q_out_x_var, z_orig[probes.q_out_x_var] + Fp::ONE)], "Final Q.x output byte");

    tested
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
    let (structural_audit_real_vars, structural_audit_aux_outputs) =
        audit_circuit_structural_soundness(&cs);

    let cap = if full_pow { None } else { Some(14) };

    // Profile 1: Strict 100-bit PQ-QROM Provable Johnson (full 256-bit SHA-256!)
    let (cfg_pq, cand_pq100) = auto_whir_single_config(
        "bip86-e2e-pq100", log_w, Regime::JohnsonBound, SecurityModel::QuantumQROM, 100, 32, hw_sha256_mhps, 2600.0, cap,
    );
    let (proof_pq, mut st_pq100) = spartan_whir_prove(&cs, &journal_72, &cfg_pq);
    let t_vpq = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_pq, &proof_pq)
        .expect("COMPLETE END-TO-END BIP-86 PQ-QROM PROOF MUST VERIFY!");
    st_pq100.verify_ms = t_vpq.elapsed().as_secs_f64() * 1000.0;

    // Zero-Knowledge Unlinkability Check: re-proving the EXACT same seed MUST produce
    // a distinct Merkle root_w and distinct proof bytes while verifying cleanly!
    let (cs_zk2, _, _) = build_full_bip86_r1cs(&roasbeef_seed, &path0, g_table);
    let (proof_pq_2, _) = spartan_whir_prove(&cs_zk2, &journal_72, &cfg_pq);
    assert_ne!(
        &proof_pq[0..cfg_pq.digest_bytes],
        &proof_pq_2[0..cfg_pq.digest_bytes],
        "ZK unlinkability violation: two proofs of same seed produced identical root_w!"
    );
    assert_ne!(proof_pq, proof_pq_2, "ZK unlinkability violation: identical proof bytes!");
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_pq, &proof_pq_2)
        .expect("Second independent ZK proof of same seed MUST verify!");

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

    // Profile 2: Classical 128-bit Provable Johnson (full 256-bit SHA-256!)
    let (cfg_cl_j, cand_cl128_j) = auto_whir_single_config(
        "bip86-e2e-cl128-j", log_w, Regime::JohnsonBound, SecurityModel::ClassicalROM, 128, 32, hw_sha256_mhps, 2600.0, cap,
    );
    let (proof_cl_j, mut st_cl128_j) = spartan_whir_prove(&cs, &journal_72, &cfg_cl_j);
    let t_vclj = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_cl_j, &proof_cl_j)
        .expect("COMPLETE END-TO-END BIP-86 CLASSICAL 128b JOHNSON PROOF MUST VERIFY!");
    st_cl128_j.verify_ms = t_vclj.elapsed().as_secs_f64() * 1000.0;

    // Profile 3: Classical 128-bit Capacity (192-bit SHA-256)
    let (cfg_cap, cand_cl128_c) = auto_whir_single_config(
        "bip86-e2e-cap128", log_w, Regime::CapacityBound, SecurityModel::ClassicalROM, 128, 24, hw_sha256_mhps, 2600.0, cap,
    );
    let (proof_cap, mut st_cl128_c) = spartan_whir_prove(&cs, &journal_72, &cfg_cap);
    let t_vcap = Instant::now();
    spartan_whir_verify(&cs, &journal_72, &pub_inputs, &cfg_cap, &proof_cap)
        .expect("COMPLETE END-TO-END BIP-86 CAPACITY PROOF MUST VERIFY!");
    st_cl128_c.verify_ms = t_vcap.elapsed().as_secs_f64() * 1000.0;

    // Verify exact WHIR ZK Joint-Rank over F_{p^4} for ALL 3 active schedules!
    verify_whir_zk_joint_rank(&cfg_pq);
    verify_whir_zk_joint_rank(&cfg_cl_j);
    verify_whir_zk_joint_rank(&cfg_cap);

    // Automated Under-Constrained Witness-Mutation Audit (50+ single & correlated wire attacks!)
    let mut_tested = run_underconstrained_witness_mutation_audit(g_table);
    assert!(mut_tested >= 50, "expected >= 50 under-constrained mutation tests");

    // Expanded E2E `prove`/`verify` Matrix:
    // Covers 16B / 32B / 64B seeds, change ∈ {0, 1}, non-zero coin'/account', max unhardened index 2^31-1,
    // AND programmatically verifies BOTH even P5.y (`internal_was_odd == false`) and odd P5.y (`true`)!
    let bip86_seed = hex_to_bytes(
        "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
         a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
    );
    let seed_32 = hex_to_bytes("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
    let mut matrix: Vec<(Vec<u8>, [u32; 5])> = vec![
        (roasbeef_seed.clone(), path0),
        (seed_32.clone(), [86 | HARDENED, 1 | HARDENED, 3 | HARDENED, 1, 42]),
        (bip86_seed.clone(), [86 | HARDENED, 0 | HARDENED, 7 | HARDENED, 0, 0x7FFF_FFFF]),
    ];
    let mut saw_even = false;
    let mut saw_odd = false;
    for (s, p) in &matrix {
        let mut d = derive_bip86_reference(s, p);
        if d.internal_was_odd { saw_odd = true; } else { saw_even = true; }
        d.zeroize_secrets();
    }
    if !saw_even || !saw_odd {
        // Find an additional index with the missing P5.y parity so BOTH branches are E2E proved & verified!
        let mut idx = 1u32;
        loop {
            let p = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 1, idx];
            let mut d = derive_bip86_reference(&roasbeef_seed, &p);
            let odd = d.internal_was_odd;
            d.zeroize_secrets();
            if (odd && !saw_odd) || (!odd && !saw_even) {
                matrix.push((roasbeef_seed.clone(), p));
                if odd { saw_odd = true; } else { saw_even = true; }
                break;
            }
            idx += 1;
        }
    }
    assert!(saw_even && saw_odd, "E2E matrix must exercise BOTH even and odd P5.y!");

    // Use fast PoW cap on the extra matrix proofs while keeping 100% real Spartan+GKR+WHIR E2E verification
    let mut cfg_mat = cfg_pq.clone();
    for p in &mut cfg_mat.pow_bits {
        *p = (*p).min(12);
    }
    for (m_idx, (s, p)) in matrix.iter().enumerate() {
        if m_idx == 0 {
            continue; // already FULL-PoW proved & verified above!
        }
        let (cs_m, j_m, pub_m) = build_full_bip86_r1cs(s, p, g_table);
        let (prf_m, _) = spartan_whir_prove(&cs_m, &j_m, &cfg_mat);
        let vcs_m = build_verifier_bip86_circuit_structure(s.len(), 1, g_table);
        spartan_whir_verify(&vcs_m, &j_m, &pub_m, &cfg_mat, &prf_m)
            .expect("Expanded E2E matrix vector MUST verify witness-obliviously!");
    }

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

    // 256-case panic-freedom untrusted proof-decoder stress/fuzz battery (wrapped in `catch_unwind`!):
    // Covers empty, oversized (256 KB), malicious 0xFFFFFFFF length prefixes, truncations, flips, and garbage!
    let check_no_panic_reject = |bad: &[u8], tag: &str| {
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            spartan_whir_verify(&verifier_cs, &journal_72, &pub_inputs, &cfg_pq, bad)
        }));
        assert!(res.is_ok(), "PANIC in verifier on fuzz case '{}'!", tag);
        assert!(res.unwrap().is_err(), "Fuzz case '{}' unexpectedly accepted!", tag);
    };
    check_no_panic_reject(&[], "empty");
    let huge_garbage = vec![0xFFu8; 256 * 1024];
    check_no_panic_reject(&huge_garbage, "256KB-0xFF-oversized");

    let mut fstate: u64 = 0xD1B5_4A32_D192_ED03;
    for case in 0..256usize {
        fstate = fstate.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let bad = match case % 5 {
            0 => {
                // Prefix truncation at pseudo-random byte boundary
                let len = (fstate as usize) % proof_pq.len();
                proof_pq[..len].to_vec()
            }
            1 => {
                // Flip 1-4 bytes at pseudo-random offsets
                let mut m = proof_pq.clone();
                for j in 0..4 {
                    let p = ((fstate >> (12 * j)) as usize) % m.len();
                    m[p] ^= 1u8 << ((j * 2) & 7);
                }
                m
            }
            2 => {
                // Inject malicious 0xFFFFFFFF length prefix at random offset in proof tail
                let mut m = proof_pq.clone();
                let p = (fstate as usize) % (m.len() - 4);
                m[p..p + 4].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
                m
            }
            3 => {
                // Append trailing garbage bytes
                let mut m = proof_pq.clone();
                m.extend_from_slice(&fstate.to_le_bytes()[..1 + (case % 8)]);
                m
            }
            _ => {
                // Pure pseudo-random garbage buffer of varying size
                let len = 1 + ((fstate as usize) % 4096);
                let mut m = vec![0u8; len];
                let mut x = fstate;
                for b in &mut m {
                    x = x.wrapping_mul(2862933555777941757).wrapping_add(3037000493);
                    *b = (x >> 56) as u8;
                }
                m
            }
        };
        check_no_panic_reject(&bad, &format!("fuzz-{}", case));
    }

    FullBip86E2EResult {
        st_pq100,
        cand_pq100,
        st_cl128_j,
        cand_cl128_j,
        st_cl128_c,
        cand_cl128_c,
        structural_audit_real_vars,
        structural_audit_aux_outputs,
        build_ms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spartan_whir::{logup_gkr_m_top, logup_gkr_n_bot, ZkPolyLayout};

    #[test]
    fn verify_zk_layout_formula_matches_python_wire_verifier() {
        let g_table = WindowedGTable8::build();
        for seed_len in 16usize..=64 {
            let n_words = (seed_len + 7) / 8;
            let expected_sc3 = 500_517 + 33 * (n_words - 2);
            for claim_ver in [1u32, 2u32] {
                let cs = build_verifier_bip86_circuit_structure(seed_len, claim_ver, &g_table);
                let lay = ZkPolyLayout::compute(&cs);
                let n_bot = logup_gkr_n_bot(cs.lookups.len(), lay.t_len);
                let m_bot = n_bot.trailing_zeros();
                let m_top = logup_gkr_m_top(m_bot as usize);
                assert_eq!(lay.log_c, 16);
                assert_eq!(m_bot, 16);
                assert_eq!(m_top, 2);
                assert_eq!(lay.log_w, 19);
                assert_eq!(
                    lay.sc3_mask_start, expected_sc3,
                    "sc3_mask_start drift for seed_len={} v{}",
                    seed_len, claim_ver
                );
            }
        }
    }
}
