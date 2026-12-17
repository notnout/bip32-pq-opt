//! Multi-Lane BIP-32 R1CS + LogUp + 3-Bit SHA Bit-GKR Circuits (Claim v3):
//!
//! 1. **Legacy Reused-Address BIP-32 Lanes (`bip44`, `bip49`, `bip84`):**
//!    Proves `seed -> compressed P5 [33 B]` for `m/{44,49,84}'/coin'/acct'/change/idx`
//!    directly without Taproot `TapTweak` SHA-256 or `t·G` (~25% less `secp256k1` work!).
//!    The verifier checks `Hash160(P5)` and the exact P2PKH / P2SH-P2WPKH / P2WPKH
//!    script commitment in plaintext.
//!
//! 2. **Native Multi-UTXO Same-Seed Batching (`batch-bip86`, `batch-bip44/49/84`, NO recursion):**
//!    Proves `N` UTXOs (`N = 1, 4, 16, 32, 64, ...`) derived from the SAME BIP-32 seed & hardened
//!    account `m/purpose'/coin'/acct'` with varying `(change_i, index_i)` inside ONE WHIR proof!
//!    Precomputes `(P4_0, c4_0, mid_0)` and `(P4_1, c4_1, mid_1)` ONCE per account and boolean-muxes
//!    per leaf, cutting each marginal UTXO to **2 SHA-512 compressions** (down from 8!).
//!
//! 3. **Opt-In Post-ECC-Disabled Reduced Statement Lanes (`leaf-scalar`, `hardened-xpriv`, `hardened-xpub`):**
//!    Explicitly domain-separated with `CLAIM_V3_FLAG_POST_ECC_REDUCED (0x08)` enforced in R1CS and
//!    gated by `--allow-post-ecc-reduced` on BOTH prover and verifier so they can NEVER be confused
//!    with full-ZK pre-Q-day proofs:
//!    - `leaf-scalar`: `seed -> untweaked leaf scalar k5 [32 B]` (2 EC muls; verifier checks `k5·G` + TapTweak).
//!    - `hardened-xpriv`: `seed -> (k3 [32 B] || c3 [32 B])` at `m/purpose'/coin'/acct'` (0 EC muls, `log_w = 17`!).
//!    - `hardened-xpub`: `seed -> (compressed P3 [33 B] || c3 [32 B])` at `m/purpose'/coin'/acct'` (1 EC mul, `log_w = 17`!).

use crate::bip32::{
    compute_batch_path_commitment, compute_outputs_merkle_root, derive_bip32_5hop_reference,
    try_ckdpriv_unhardened_ref, try_ckdpub_unhardened_ref, StatementLane, CLAIM_V3_FLAG_BATCH,
    CLAIM_V3_FLAG_FULL_ZK, CLAIM_V3_FLAG_POST_ECC_REDUCED, CLAIM_V3_FLAG_SPEND_V2, HARDENED,
};
use crate::bip86_full_circuit::{build_full_bip86_r1cs_with_binding, SpendBindingV2};
use crate::gadget_secp256k1::{
    enforce_byte, enforce_lt_secp_n, enforce_u256_nonzero, gadget_bip32_scalar_add,
    gadget_fixed_base_mul_add, gadget_normalize_even_y_11, gadget_y_parity_11, limbs24_to_limbs32,
    register_byte_table, register_g8_table, register_u11_table, Limbs32, PointVars11, SecpTableIds,
};
use crate::koala::Fp;
use crate::r1cs::{ConstraintSystem, LinearComb, Var};
use crate::secp256k1::{point_add_ref, scalar_mul_ref, AffinePoint, WindowedGTable8, SECP_G, SECP_N, U256};
use crate::sha::{
    bitcoin_seed_hmac_midstates, hash160, legacy_script_pubkey, tagged_hash_taptweak_fast,
    taptweak_midstate,
};
use crate::sha_bitgkr::{
    gadget_hmac_sha512_const_key_bitgkr, gadget_hmac_sha512_key32_bitgkr,
    gadget_hmac_sha512_key32_left32_bitgkr, gadget_hmac_sha512_precompute_key32_midstates,
    gadget_hmac_sha512_with_dyn_midstates_bitgkr, gadget_sha256_multi_block_bitgkr,
    gadget_sha256_single_block_bitgkr, mux_hmac_sha512_midstates, register_hmac_xor_table,
    ShaBitGkrSchedule, SHA256_IV,
};

#[inline]
fn be32_to_le_limbs(be: &[Var; 32]) -> Limbs32 {
    std::array::from_fn(|i| be[31 - i])
}

#[inline]
fn le_limbs_to_be32(le: &Limbs32) -> [Var; 32] {
    std::array::from_fn(|i| le[31 - i])
}

fn alloc_const_byte(cs: &mut ConstraintSystem, val: u8) -> Var {
    let v = cs.alloc_witness(Fp::new(val as u32));
    cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(val as u32)));
    v
}

/// Boolean-select between `a` (`sel = 0`) and `b` (`sel = 1`), given `sel ∈ {0, 1}` already enforced.
fn mux_var(cs: &mut ConstraintSystem, sel: Var, a: Var, b: Var) -> Var {
    let val = if cs.z[sel].0 == 1 { cs.z[b] } else { cs.z[a] };
    let out = cs.alloc_witness(val);
    // sel * (b - a) == out - a
    let mut diff = LinearComb::var(b);
    diff.add_term(a, -Fp::ONE);
    let mut rhs = LinearComb::var(out);
    rhs.add_term(a, -Fp::ONE);
    cs.enforce(LinearComb::var(sel), diff, rhs);
    out
}

/// Enforce `p_comp` (4 LE byte vars) is hardened (`b3 >= 128`).
fn enforce_hardened_le4(cs: &mut ConstraintSystem, id_byte: u32, le: &[Var; 4]) {
    let b3_val = cs.z[le[3]].0;
    assert!(b3_val >= 128, "expected hardened BIP-32 component (b3 >= 128)");
    let lo7 = cs.alloc_witness(Fp::new(b3_val - 128));
    enforce_byte(cs, id_byte, lo7);
    let lo7_x2 = cs.alloc_witness(Fp::new((b3_val - 128) * 2));
    enforce_byte(cs, id_byte, lo7_x2);
    cs.enforce_eq(LinearComb::scaled_var(lo7, Fp::TWO), LinearComb::var(lo7_x2));
    let mut rhs = LinearComb::var(lo7);
    rhs.add_term(0, Fp::new(128));
    cs.enforce_eq(LinearComb::var(le[3]), rhs);
}

/// Enforce `p_comp` (4 LE byte vars) is unhardened (`b3 < 128`).
fn enforce_unhardened_le4(cs: &mut ConstraintSystem, id_byte: u32, le: &[Var; 4]) {
    let b3_val = cs.z[le[3]].0;
    assert!(b3_val < 128, "expected unhardened BIP-32 component (b3 < 128)");
    let b3_x2 = cs.alloc_witness(Fp::new(b3_val * 2));
    enforce_byte(cs, id_byte, b3_x2);
    cs.enforce_eq(LinearComb::scaled_var(le[3], Fp::TWO), LinearComb::var(b3_x2));
}

/// Enforce `p_comp` (4 LE byte vars) equals `purpose | HARDENED`.
fn enforce_purpose_hardened_le4(cs: &mut ConstraintSystem, le: &[Var; 4], purpose: u32) {
    assert!(
        matches!(purpose, 44 | 49 | 84 | 86),
        "unsupported BIP-32 purpose {} (expected 44, 49, 84, or 86)",
        purpose
    );
    cs.enforce_eq(LinearComb::var(le[0]), LinearComb::constant(Fp::new(purpose)));
    cs.enforce_eq(LinearComb::var(le[1]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(le[2]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(le[3]), LinearComb::constant(Fp::new(0x80)));
}

/// Enforce `p_comp` (4 LE byte vars) is a valid BIP-32 change branch (`0` or `1`).
fn enforce_change_le4(cs: &mut ConstraintSystem, le: &[Var; 4]) {
    cs.enforce_bool(le[0]);
    cs.enforce_eq(LinearComb::var(le[1]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(le[2]), LinearComb::zero());
    cs.enforce_eq(LinearComb::var(le[3]), LinearComb::zero());
}

/// Compress a `PointVars11` into `(prefix_byte ∈ {2, 3}, px_be [32 B])`.
fn compress_secp_point(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    id_u11: u32,
    pt: &PointVars11,
) -> (Var, [Var; 32]) {
    let odd_v = gadget_y_parity_11(cs, id_u11, pt.y[0]);
    let prefix_val = 2 + cs.z[odd_v].0;
    let prefix_v = cs.alloc_witness(Fp::new(prefix_val));
    let mut pref_rhs = LinearComb::constant(Fp::TWO);
    pref_rhs.add_term(odd_v, Fp::ONE);
    cs.enforce_eq(LinearComb::var(prefix_v), pref_rhs);
    let x_bytes = limbs24_to_limbs32(cs, id_byte, id_u11, &pt.x);
    let px_be = le_limbs_to_be32(&x_bytes);
    (prefix_v, px_be)
}

/// Assemble Claim v3 binary journal:
/// `[0..4] version=3 | [4..8] flags | [8..12] lane_id | [12..16] purpose | [16..20] batch_n
///  | [20..52] path_commitment | [52..52+out_len] outputs_payload | optional 40B spend_v2`.
pub fn assemble_claim_v3_journal(
    flags: u32,
    lane: StatementLane,
    purpose: u32,
    batch_n: u32,
    path_commitment: &[u8; 32],
    outputs_payload: &[u8],
    spend_v2: Option<&SpendBindingV2>,
) -> (Vec<u8>, Vec<u8>) {
    let core_len = 52 + outputs_payload.len();
    let mut core = Vec::with_capacity(core_len);
    core.extend_from_slice(&3u32.to_le_bytes());
    core.extend_from_slice(&flags.to_le_bytes());
    core.extend_from_slice(&(lane as u32).to_le_bytes());
    core.extend_from_slice(&purpose.to_le_bytes());
    core.extend_from_slice(&batch_n.to_le_bytes());
    core.extend_from_slice(path_commitment);
    core.extend_from_slice(outputs_payload);

    let mut journal = Vec::with_capacity(core_len + if spend_v2.is_some() { 40 } else { 0 });
    journal.extend_from_slice(&core);
    if let Some(v2) = spend_v2 {
        journal.extend_from_slice(&v2.sighash_digest);
        journal.extend_from_slice(&v2.sighash_type.to_le_bytes());
        journal.extend_from_slice(&v2.input_index.to_le_bytes());
    }
    (core, journal)
}

/// Bind the 20-byte Claim v3 fixed header (`version=3, flags, lane_id, purpose, batch_n`) in R1CS!
fn enforce_claim_v3_header(
    cs: &mut ConstraintSystem,
    pub_vars: &[Var],
    flags: u32,
    lane: StatementLane,
    purpose: u32,
    batch_n: u32,
) {
    let words = [3u32, flags, lane as u32, purpose, batch_n];
    for (w_idx, &w) in words.iter().enumerate() {
        let le = w.to_le_bytes();
        for b in 0..4 {
            cs.enforce_eq(
                LinearComb::var(pub_vars[4 * w_idx + b]),
                LinearComb::constant(Fp::new(le[b] as u32)),
            );
        }
    }
}

/// Derive master `(k0, c0)` + 3 hardened hops `(p0, p1, p2)` inside 3-Bit Bit-GKR (`14` SHA-512 compressions).
fn gadget_master_and_3_hardened(
    cs: &mut ConstraintSystem,
    sha_sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    id_hmac_xor: u32,
    seed_vars: &[Var],
    prefix_le: &[[Var; 4]; 3],
) -> (Limbs32, [Var; 32]) {
    let (seed_in_mid, seed_out_mid) = bitcoin_seed_hmac_midstates();
    let i0 = gadget_hmac_sha512_const_key_bitgkr(
        cs, sha_sched, id_byte, seed_in_mid, seed_out_mid, seed_vars,
    );
    let i0_l: [Var; 32] = i0[0..32].try_into().unwrap();
    let mut k = be32_to_le_limbs(&i0_l);
    let mut c: [Var; 32] = i0[32..64].try_into().unwrap();
    enforce_lt_secp_n(cs, id_byte, &k);
    enforce_u256_nonzero(cs, &k);

    let zero_byte = alloc_const_byte(cs, 0x00);
    for p_idx in 0..3usize {
        let k_be = le_limbs_to_be32(&k);
        let mut data = Vec::with_capacity(37);
        data.push(zero_byte);
        data.extend_from_slice(&k_be);
        data.push(prefix_le[p_idx][3]);
        data.push(prefix_le[p_idx][2]);
        data.push(prefix_le[p_idx][1]);
        data.push(prefix_le[p_idx][0]);
        let i_next = gadget_hmac_sha512_key32_bitgkr(cs, sha_sched, id_byte, id_hmac_xor, &c, &data);
        let il_be: [Var; 32] = i_next[0..32].try_into().unwrap();
        let il = be32_to_le_limbs(&il_be);
        k = gadget_bip32_scalar_add(cs, id_byte, &il, &k);
        c = i_next[32..64].try_into().unwrap();
    }
    (k, c)
}

/// Compute single-block `SHA256("bip32-pq-zkp:path:v1" || n_le32 || path_le[0..n])` in Bit-GKR.
fn gadget_single_path_commitment(
    cs: &mut ConstraintSystem,
    sha_sched: &mut ShaBitGkrSchedule,
    id_byte: u32,
    path_le: &[[Var; 4]],
) -> [Var; 32] {
    let n = path_le.len();
    assert!(n <= 7, "single-block path commitment supports up to 7 hops");
    let mut msg_opt: Vec<Option<Var>> = Vec::with_capacity(24 + 4 * n);
    let mut msg_const: Vec<u8> = Vec::with_capacity(24 + 4 * n);
    for &b in b"bip32-pq-zkp:path:v1" {
        msg_opt.push(None);
        msg_const.push(b);
    }
    for &b in &(n as u32).to_le_bytes() {
        msg_opt.push(None);
        msg_const.push(b);
    }
    for comp in path_le {
        for &bv in comp {
            msg_opt.push(Some(bv));
            msg_const.push(0);
        }
    }
    gadget_sha256_single_block_bitgkr(cs, sha_sched, id_byte, SHA256_IV, 0, &msg_opt, &msg_const)
}

// ============================================================================
// #1. Legacy Reused-Address BIP-32 Lanes (`bip44`, `bip49`, `bip84`)
// ============================================================================

/// Build a full-ZK 100%-sound R1CS + LogUp + 3-Bit Bit-GKR circuit for Legacy Reused-Address
/// BIP-44 (`P2PKH`), BIP-49 (`P2SH-P2WPKH`), or BIP-84 (`P2WPKH`) proving:
///   `∃ (seed, path = [purpose', coin', acct', change, idx])` deriving compressed `P5 [33 B]`.
/// Skips Taproot `TapTweak` SHA-256 and `t·G` (~25% less `secp256k1` work than BIP-86!).
/// Verifier computes `Hash160(P5)` and the exact script commitment in plaintext.
pub fn build_legacy_bip32_r1cs(
    seed: &[u8],
    path: &[u32; 5],
    lane: StatementLane,
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>) {
    let purpose = match lane {
        StatementLane::Bip44 => 44u32,
        StatementLane::Bip49 => 49u32,
        StatementLane::Bip84 => 84u32,
        _ => panic!("build_legacy_bip32_r1cs expects Bip44, Bip49, or Bip84"),
    };
    assert_eq!(path[0], purpose | HARDENED, "path[0] must match lane purpose {}'", purpose);

    let derived = derive_bip32_5hop_reference(seed, path);
    let flags = CLAIM_V3_FLAG_FULL_ZK | if spend_v2.is_some() { CLAIM_V3_FLAG_SPEND_V2 } else { 0 };
    let (journal_core, journal) = assemble_claim_v3_journal(
        flags,
        lane,
        purpose,
        1,
        &derived.path_commitment_5,
        &derived.p5_compressed,
        spend_v2,
    );

    let mut cs = ConstraintSystem::new();
    let mut pub_vars = Vec::with_capacity(journal_core.len());
    let mut pub_inputs_fp = Vec::with_capacity(journal_core.len());
    for &b in &journal_core {
        let f = Fp::new(b as u32);
        pub_vars.push(cs.alloc_public(f));
        pub_inputs_fp.push(f);
    }

    let id_byte = register_byte_table(&mut cs);
    let id_u11 = register_u11_table(&mut cs);
    let id_g8 = register_g8_table(&mut cs, g_table);
    let secp_tids = SecpTableIds { id_byte, id_u11, id_g8 };
    let id_hmac_xor = register_hmac_xor_table(&mut cs);
    let mut sha_sched = ShaBitGkrSchedule::default();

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

    // Path shape + commitment
    enforce_purpose_hardened_le4(&mut cs, &path_le[0], purpose);
    enforce_hardened_le4(&mut cs, id_byte, &path_le[1]);
    enforce_hardened_le4(&mut cs, id_byte, &path_le[2]);
    enforce_change_le4(&mut cs, &path_le[3]);
    enforce_unhardened_le4(&mut cs, id_byte, &path_le[4]);

    let computed_c = gadget_single_path_commitment(&mut cs, &mut sha_sched, id_byte, &path_le);
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(computed_c[i]), LinearComb::var(pub_vars[20 + i]));
    }

    // Master + 3 hardened hops -> (k3, c3), then P3 = k3*G
    let prefix_le = [path_le[0], path_le[1], path_le[2]];
    let (mut k, mut c) = gadget_master_and_3_hardened(
        &mut cs, &mut sha_sched, id_byte, id_hmac_xor, &seed_vars, &prefix_le,
    );
    let mut cur_pub = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);

    // 2 unhardened hops (`p3 = change`, `p4 = index` using `left32`!)
    for p_idx in 3..5usize {
        let (prefix_v, px_be) = compress_secp_point(&mut cs, id_byte, id_u11, &cur_pub);
        let mut data = Vec::with_capacity(37);
        data.push(prefix_v);
        data.extend_from_slice(&px_be);
        data.push(path_le[p_idx][3]);
        data.push(path_le[p_idx][2]);
        data.push(path_le[p_idx][1]);
        data.push(path_le[p_idx][0]);
        let il_be: [Var; 32] = if p_idx == 4 {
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

    // Bind Claim v3 header + compressed `P5 [33 B]` to `pub_vars[52..85]`!
    enforce_claim_v3_header(&mut cs, &pub_vars, flags, lane, purpose, 1);
    let (p5_pref, p5_x_be) = compress_secp_point(&mut cs, id_byte, id_u11, &cur_pub);
    cs.enforce_eq(LinearComb::var(p5_pref), LinearComb::var(pub_vars[52]));
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(p5_x_be[i]), LinearComb::var(pub_vars[53 + i]));
    }

    sha_sched.allocate_blind_rows(&mut cs, None);
    cs.sha_bitgkr = sha_sched;
    (cs, journal, pub_inputs_fp)
}

// ============================================================================
// #2. Native Multi-UTXO Same-Seed Batching (No Recursion!)
// ============================================================================

/// Build a single full-ZK R1CS + LogUp + 3-Bit Bit-GKR circuit proving `N` UTXOs derived from
/// the SAME BIP-32 seed & hardened account `prefix3 = [purpose', coin', acct']` across arbitrary
/// unhardened leaves `leaves = [(change_0, idx_0), ..., (change_{N-1}, idx_{N-1})]`!
///
/// Uses the Shared-Change-Midstate optimization: precomputes `(P4_0, c4_0, mid_0)` and
/// `(P4_1, c4_1, mid_1)` ONCE per account and boolean-muxes per leaf via `change_i ∈ {0, 1}`,
/// cutting marginal per-UTXO SHA-512 work from 8 compressions down to **2 compressions**!
pub fn build_batch_bip32_r1cs(
    seed: &[u8],
    prefix3: &[u32; 3],
    leaves: &[(u32, u32)],
    lane: StatementLane,
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>, [u8; 32]) {
    assert!(!leaves.is_empty(), "batch must contain at least 1 UTXO");
    let (purpose, is_taproot) = match lane {
        StatementLane::BatchBip86 => (86u32, true),
        StatementLane::BatchBip44 => (44u32, false),
        StatementLane::BatchBip49 => (49u32, false),
        StatementLane::BatchBip84 => (84u32, false),
        _ => panic!("build_batch_bip32_r1cs expects a Batch* lane"),
    };
    assert_eq!(prefix3[0], purpose | HARDENED, "prefix3[0] must match lane purpose {}'", purpose);

    let batch_n = leaves.len() as u32;
    let path_commitment = compute_batch_path_commitment(prefix3, leaves);

    // Derive ground-truth outputs for Claim v3 + outputs_merkle_root
    let item_bytes = lane.output_item_bytes();
    let mut outputs_payload = Vec::with_capacity(leaves.len() * item_bytes);
    let mut output_items: Vec<Vec<u8>> = Vec::with_capacity(leaves.len());
    for &(ch, idx) in leaves {
        assert!(ch <= 1 && idx < HARDENED, "invalid leaf ({}, {})", ch, idx);
        let path5 = [prefix3[0], prefix3[1], prefix3[2], ch, idx];
        let d = derive_bip32_5hop_reference(seed, &path5);
        if is_taproot {
            outputs_payload.extend_from_slice(&d.taproot_q_x);
            output_items.push(d.taproot_q_x.to_vec());
        } else {
            outputs_payload.extend_from_slice(&d.p5_compressed);
            output_items.push(d.p5_compressed.to_vec());
        }
    }
    let output_slices: Vec<&[u8]> = output_items.iter().map(|v| v.as_slice()).collect();
    let outputs_merkle_root = compute_outputs_merkle_root(&output_slices);

    let flags = CLAIM_V3_FLAG_FULL_ZK
        | if batch_n > 1 { CLAIM_V3_FLAG_BATCH } else { 0 }
        | if spend_v2.is_some() { CLAIM_V3_FLAG_SPEND_V2 } else { 0 };
    let (journal_core, journal) = assemble_claim_v3_journal(
        flags,
        lane,
        purpose,
        batch_n,
        &path_commitment,
        &outputs_payload,
        spend_v2,
    );

    let mut cs = ConstraintSystem::new();
    let mut pub_vars = Vec::with_capacity(journal_core.len());
    let mut pub_inputs_fp = Vec::with_capacity(journal_core.len());
    for &b in &journal_core {
        let f = Fp::new(b as u32);
        pub_vars.push(cs.alloc_public(f));
        pub_inputs_fp.push(f);
    }

    let id_byte = register_byte_table(&mut cs);
    let id_u11 = register_u11_table(&mut cs);
    let id_g8 = register_g8_table(&mut cs, g_table);
    let secp_tids = SecpTableIds { id_byte, id_u11, id_g8 };
    let id_hmac_xor = register_hmac_xor_table(&mut cs);
    let mut sha_sched = ShaBitGkrSchedule::default();

    // Private seed bytes
    let mut seed_vars = Vec::with_capacity(seed.len());
    for &b in seed {
        let v = cs.alloc_witness(Fp::new(b as u32));
        enforce_byte(&mut cs, id_byte, v);
        seed_vars.push(v);
    }

    // Hardened prefix3 = [purpose', coin', acct']
    let mut prefix_le: [[Var; 4]; 3] = [[0; 4]; 3];
    for (p_idx, &comp) in prefix3.iter().enumerate() {
        let le = comp.to_le_bytes();
        for b_i in 0..4 {
            let v = cs.alloc_witness(Fp::new(le[b_i] as u32));
            enforce_byte(&mut cs, id_byte, v);
            prefix_le[p_idx][b_i] = v;
        }
    }
    enforce_purpose_hardened_le4(&mut cs, &prefix_le[0], purpose);
    enforce_hardened_le4(&mut cs, id_byte, &prefix_le[1]);
    enforce_hardened_le4(&mut cs, id_byte, &prefix_le[2]);

    // Private per-leaf `(change_i, idx_i)` witness bytes
    let mut leaf_vars: Vec<([Var; 4], [Var; 4])> = Vec::with_capacity(leaves.len());
    for &(ch, idx) in leaves {
        let mut ch_le = [0usize; 4];
        let mut idx_le = [0usize; 4];
        for b_i in 0..4 {
            let vc = cs.alloc_witness(Fp::new(ch.to_le_bytes()[b_i] as u32));
            enforce_byte(&mut cs, id_byte, vc);
            ch_le[b_i] = vc;
            let vi = cs.alloc_witness(Fp::new(idx.to_le_bytes()[b_i] as u32));
            enforce_byte(&mut cs, id_byte, vi);
            idx_le[b_i] = vi;
        }
        enforce_change_le4(&mut cs, &ch_le);
        enforce_unhardened_le4(&mut cs, id_byte, &idx_le);
        leaf_vars.push((ch_le, idx_le));
    }

    // Multi-block batch path commitment:
    // `SHA256("bip32-pq-zkp:batch-path:v1" || N_le32 || p0..p2_le32 || (ch_i_le32 || idx_i_le32)...)`
    let mut msg_opt: Vec<Option<Var>> = Vec::with_capacity(42 + 8 * leaves.len());
    let mut msg_const: Vec<u8> = Vec::with_capacity(42 + 8 * leaves.len());
    for &b in b"bip32-pq-zkp:batch-path:v1" {
        msg_opt.push(None);
        msg_const.push(b);
    }
    for &b in &batch_n.to_le_bytes() {
        msg_opt.push(None);
        msg_const.push(b);
    }
    for p_idx in 0..3 {
        for b_i in 0..4 {
            msg_opt.push(Some(prefix_le[p_idx][b_i]));
            msg_const.push(0);
        }
    }
    for &(ch_le, idx_le) in &leaf_vars {
        for &bv in &ch_le {
            msg_opt.push(Some(bv));
            msg_const.push(0);
        }
        for &bv in &idx_le {
            msg_opt.push(Some(bv));
            msg_const.push(0);
        }
    }
    let computed_c = gadget_sha256_multi_block_bitgkr(
        &mut cs, &mut sha_sched, id_byte, SHA256_IV, 0, &msg_opt, &msg_const,
    );
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(computed_c[i]), LinearComb::var(pub_vars[20 + i]));
    }

    // Shared master + 3 hardened hops -> (k3, c3), P3 = k3*G, and precomputed mid_c3!
    let (k3, c3) = gadget_master_and_3_hardened(
        &mut cs, &mut sha_sched, id_byte, id_hmac_xor, &seed_vars, &prefix_le,
    );
    let p3 = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k3);
    let (p3_pref, p3_x_be) = compress_secp_point(&mut cs, id_byte, id_u11, &p3);
    let mid_c3 = gadget_hmac_sha512_precompute_key32_midstates(
        &mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c3,
    );

    // Precompute BOTH change=0 and change=1 account branches ONCE (sharing `mid_c3`!)
    let zero_b = alloc_const_byte(&mut cs, 0x00);
    let one_b = alloc_const_byte(&mut cs, 0x01);

    let mut build_change_branch = |ch_byte: Var| -> (Limbs32, Var, [Var; 32], crate::sha_bitgkr::HmacSha512KeyMidstate) {
        let mut data = Vec::with_capacity(37);
        data.push(p3_pref);
        data.extend_from_slice(&p3_x_be);
        data.push(zero_b);
        data.push(zero_b);
        data.push(zero_b);
        data.push(ch_byte);
        let (il_be, ir_opt) = gadget_hmac_sha512_with_dyn_midstates_bitgkr(
            &mut cs, &mut sha_sched, id_byte, &mid_c3, &data, true,
        );
        let il = be32_to_le_limbs(&il_be);
        let k4 = gadget_bip32_scalar_add(&mut cs, id_byte, &il, &k3);
        let p4 = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k4);
        let (p4_pref, p4_x_be) = compress_secp_point(&mut cs, id_byte, id_u11, &p4);
        let c4 = ir_opt.unwrap();
        let mid_c4 = gadget_hmac_sha512_precompute_key32_midstates(
            &mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c4,
        );
        (k4, p4_pref, p4_x_be, mid_c4)
    };
    let (k4_0, p4_pref_0, p4_x_0, mid_c4_0) = build_change_branch(zero_b);
    let (k4_1, p4_pref_1, p4_x_1, mid_c4_1) = build_change_branch(one_b);

    let tt_mid = taptweak_midstate();
    let tt_const = [0u8; 32];

    // Per-UTXO loop: ONLY 2 SHA-512 compressions + 1 (legacy) or 2 (Taproot) EC muls per UTXO!
    for (u_idx, &(ch_le, idx_le)) in leaf_vars.iter().enumerate() {
        let sel = ch_le[0]; // Already boolean-enforced (`0` or `1`)
        let k4_sel: Limbs32 = std::array::from_fn(|j| mux_var(&mut cs, sel, k4_0[j], k4_1[j]));
        let p4_pref_sel = mux_var(&mut cs, sel, p4_pref_0, p4_pref_1);
        let p4_x_sel: [Var; 32] = std::array::from_fn(|j| mux_var(&mut cs, sel, p4_x_0[j], p4_x_1[j]));
        let mid_sel = mux_hmac_sha512_midstates(&mut cs, &mut sha_sched, sel, &mid_c4_0, &mid_c4_1);

        let mut data = Vec::with_capacity(37);
        data.push(p4_pref_sel);
        data.extend_from_slice(&p4_x_sel);
        data.push(idx_le[3]);
        data.push(idx_le[2]);
        data.push(idx_le[1]);
        data.push(idx_le[0]);

        let (il_be, _) = gadget_hmac_sha512_with_dyn_midstates_bitgkr(
            &mut cs, &mut sha_sched, id_byte, &mid_sel, &data, false,
        );
        let il = be32_to_le_limbs(&il_be);
        let k5 = gadget_bip32_scalar_add(&mut cs, id_byte, &il, &k4_sel);
        let p5 = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k5);

        let pub_off = 52 + u_idx * item_bytes;
        if is_taproot {
            let p_even = gadget_normalize_even_y_11(&mut cs, id_u11, p5);
            let p_even_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &p_even.x);
            let p_even_x_be = le_limbs_to_be32(&p_even_x_bytes);
            let tt_opt: [Option<Var>; 32] = std::array::from_fn(|i| Some(p_even_x_be[i]));
            let tweak_be = gadget_sha256_single_block_bitgkr(
                &mut cs, &mut sha_sched, id_byte, tt_mid, 64, &tt_opt, &tt_const,
            );
            let tweak_le = be32_to_le_limbs(&tweak_be);
            enforce_lt_secp_n(&mut cs, id_byte, &tweak_le);
            enforce_u256_nonzero(&mut cs, &tweak_le);
            let q_out = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, Some(p_even), &tweak_le);
            let q_x_bytes = limbs24_to_limbs32(&mut cs, id_byte, id_u11, &q_out.x);
            let q_x_be = le_limbs_to_be32(&q_x_bytes);
            for i in 0..32 {
                cs.enforce_eq(LinearComb::var(q_x_be[i]), LinearComb::var(pub_vars[pub_off + i]));
            }
        } else {
            let (p5_pref, p5_x_be) = compress_secp_point(&mut cs, id_byte, id_u11, &p5);
            cs.enforce_eq(LinearComb::var(p5_pref), LinearComb::var(pub_vars[pub_off]));
            for i in 0..32 {
                cs.enforce_eq(LinearComb::var(p5_x_be[i]), LinearComb::var(pub_vars[pub_off + 1 + i]));
            }
        }
    }

    enforce_claim_v3_header(&mut cs, &pub_vars, flags, lane, purpose, batch_n);
    sha_sched.allocate_blind_rows(&mut cs, None);
    cs.sha_bitgkr = sha_sched;
    (cs, journal, pub_inputs_fp, outputs_merkle_root)
}

// ============================================================================
// #3. Opt-In Post-ECC-Disabled Reduced Statement Lanes (`0x08` flag!)
// ============================================================================

/// **POST-ECC-DISABLED REDUCED LANE (`leaf-scalar`):**
/// Proves `seed -> untweaked leaf scalar k5 [32 B]` at `m/purpose'/coin'/acct'/change/idx`,
/// skipping `P5 = k5·G` and `t·G` (~50% less `secp256k1` work!).
/// Verifier checks `k5·G` (+ `TapTweak` for `purpose == 86`, or `Hash160` for `44/49/84`) in plaintext.
///
/// **SECURITY WARNING:** Reveals the leaf private scalar `k5`! ONLY safe after Bitcoin has
/// disabled legacy ECC (ECDSA/Schnorr) spending on-chain. Domain-separated with flag `0x08`
/// (`CLAIM_V3_FLAG_POST_ECC_REDUCED`) so it can NEVER verify under a full-ZK verifier.
pub fn build_reduced_leaf_scalar_r1cs(
    seed: &[u8],
    path: &[u32; 5],
    purpose: u32,
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>) {
    assert_eq!(path[0], purpose | HARDENED, "path[0] must match purpose {}'", purpose);
    let derived = derive_bip32_5hop_reference(seed, path);
    let k5_be_bytes = derived.k5.to_be_bytes();
    let flags = CLAIM_V3_FLAG_POST_ECC_REDUCED
        | if spend_v2.is_some() { CLAIM_V3_FLAG_SPEND_V2 } else { 0 };
    let (journal_core, journal) = assemble_claim_v3_journal(
        flags,
        StatementLane::ReducedLeafScalar,
        purpose,
        1,
        &derived.path_commitment_5,
        &k5_be_bytes,
        spend_v2,
    );

    let mut cs = ConstraintSystem::new();
    let mut pub_vars = Vec::with_capacity(journal_core.len());
    let mut pub_inputs_fp = Vec::with_capacity(journal_core.len());
    for &b in &journal_core {
        let f = Fp::new(b as u32);
        pub_vars.push(cs.alloc_public(f));
        pub_inputs_fp.push(f);
    }

    let id_byte = register_byte_table(&mut cs);
    let id_u11 = register_u11_table(&mut cs);
    let id_g8 = register_g8_table(&mut cs, g_table);
    let secp_tids = SecpTableIds { id_byte, id_u11, id_g8 };
    let id_hmac_xor = register_hmac_xor_table(&mut cs);
    let mut sha_sched = ShaBitGkrSchedule::default();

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

    enforce_purpose_hardened_le4(&mut cs, &path_le[0], purpose);
    enforce_hardened_le4(&mut cs, id_byte, &path_le[1]);
    enforce_hardened_le4(&mut cs, id_byte, &path_le[2]);
    enforce_change_le4(&mut cs, &path_le[3]);
    enforce_unhardened_le4(&mut cs, id_byte, &path_le[4]);

    let computed_c = gadget_single_path_commitment(&mut cs, &mut sha_sched, id_byte, &path_le);
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(computed_c[i]), LinearComb::var(pub_vars[20 + i]));
    }

    let prefix_le = [path_le[0], path_le[1], path_le[2]];
    let (mut k, mut c) = gadget_master_and_3_hardened(
        &mut cs, &mut sha_sched, id_byte, id_hmac_xor, &seed_vars, &prefix_le,
    );
    // P3 = k3*G -> unhardened change -> P4 = k4*G -> unhardened index -> k5 ONLY (NO P5 = k5*G!)
    let p3 = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);
    let (p3_pref, p3_x_be) = compress_secp_point(&mut cs, id_byte, id_u11, &p3);
    let mut data3 = Vec::with_capacity(37);
    data3.push(p3_pref);
    data3.extend_from_slice(&p3_x_be);
    data3.push(path_le[3][3]);
    data3.push(path_le[3][2]);
    data3.push(path_le[3][1]);
    data3.push(path_le[3][0]);
    let i4 = gadget_hmac_sha512_key32_bitgkr(&mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c, &data3);
    let il4_be: [Var; 32] = i4[0..32].try_into().unwrap();
    let il4 = be32_to_le_limbs(&il4_be);
    k = gadget_bip32_scalar_add(&mut cs, id_byte, &il4, &k);
    c = i4[32..64].try_into().unwrap();

    let p4 = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k);
    let (p4_pref, p4_x_be) = compress_secp_point(&mut cs, id_byte, id_u11, &p4);
    let mut data4 = Vec::with_capacity(37);
    data4.push(p4_pref);
    data4.extend_from_slice(&p4_x_be);
    data4.push(path_le[4][3]);
    data4.push(path_le[4][2]);
    data4.push(path_le[4][1]);
    data4.push(path_le[4][0]);
    let il5_be = gadget_hmac_sha512_key32_left32_bitgkr(&mut cs, &mut sha_sched, id_byte, id_hmac_xor, &c, &data4);
    let il5 = be32_to_le_limbs(&il5_be);
    k = gadget_bip32_scalar_add(&mut cs, id_byte, &il5, &k);
    let k5_be = le_limbs_to_be32(&k);

    enforce_claim_v3_header(&mut cs, &pub_vars, flags, StatementLane::ReducedLeafScalar, purpose, 1);
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(k5_be[i]), LinearComb::var(pub_vars[52 + i]));
    }

    sha_sched.allocate_blind_rows(&mut cs, None);
    cs.sha_bitgkr = sha_sched;
    (cs, journal, pub_inputs_fp)
}

/// **POST-ECC-DISABLED REDUCED HARDENED-ACCOUNT LANES (`hardened-xpriv`, `hardened-xpub`):**
/// Proves ONLY the 3-hop hardened account prefix `m/purpose'/coin'/acct'`:
/// - `output_xpub = false` (`hardened-xpriv`): outputs `(k3 [32 B] || c3 [32 B])` with **0 `secp256k1` muls**
///   and only `512` lookup table rows (`T_byte` + `T_hmac_xor`) -> fits cleanly in **`log_w = 17`**!
/// - `output_xpub = true` (`hardened-xpub`): outputs `(compressed P3 [33 B] || c3 [32 B])` with **1 `secp256k1` mul**
///   -> also fits cleanly in **`log_w = 17`**!
///
/// **SECURITY WARNING:** Reveals the account extended key (`xpriv` or `xpub`), linking all sibling
/// addresses under the account (and for `xpriv`, exposing account signing keys). ONLY safe after
/// Bitcoin has disabled legacy ECC spending AND when the user accepts sibling address linking!
/// Domain-separated with flag `0x08` (`CLAIM_V3_FLAG_POST_ECC_REDUCED`).
pub fn build_reduced_hardened_r1cs(
    seed: &[u8],
    prefix3: &[u32; 3],
    purpose: u32,
    output_xpub: bool,
    spend_v2: Option<&SpendBindingV2>,
    g_table: &WindowedGTable8,
) -> (ConstraintSystem, Vec<u8>, Vec<Fp>) {
    assert_eq!(prefix3[0], purpose | HARDENED, "prefix3[0] must match purpose {}'", purpose);
    let lane = if output_xpub {
        StatementLane::ReducedHardenedXpub
    } else {
        StatementLane::ReducedHardenedXpriv
    };
    let path5_dummy = [prefix3[0], prefix3[1], prefix3[2], 0, 0];
    let derived = derive_bip32_5hop_reference(seed, &path5_dummy);

    let mut payload = Vec::with_capacity(if output_xpub { 65 } else { 64 });
    if output_xpub {
        payload.extend_from_slice(&derived.p3.ser_compressed());
    } else {
        payload.extend_from_slice(&derived.k3.to_be_bytes());
    }
    payload.extend_from_slice(&derived.c3);

    let flags = CLAIM_V3_FLAG_POST_ECC_REDUCED
        | if spend_v2.is_some() { CLAIM_V3_FLAG_SPEND_V2 } else { 0 };
    let (journal_core, journal) = assemble_claim_v3_journal(
        flags,
        lane,
        purpose,
        1,
        &derived.path_commitment_3,
        &payload,
        spend_v2,
    );

    let mut cs = ConstraintSystem::new();
    let mut pub_vars = Vec::with_capacity(journal_core.len());
    let mut pub_inputs_fp = Vec::with_capacity(journal_core.len());
    for &b in &journal_core {
        let f = Fp::new(b as u32);
        pub_vars.push(cs.alloc_public(f));
        pub_inputs_fp.push(f);
    }

    let id_byte = register_byte_table(&mut cs);
    let id_hmac_xor = register_hmac_xor_table(&mut cs);
    let secp_tids_opt = if output_xpub {
        let id_u11 = register_u11_table(&mut cs);
        let id_g8 = register_g8_table(&mut cs, g_table);
        Some(SecpTableIds { id_byte, id_u11, id_g8 })
    } else {
        None
    };
    let mut sha_sched = ShaBitGkrSchedule::default();

    let mut seed_vars = Vec::with_capacity(seed.len());
    for &b in seed {
        let v = cs.alloc_witness(Fp::new(b as u32));
        enforce_byte(&mut cs, id_byte, v);
        seed_vars.push(v);
    }

    let mut prefix_le: [[Var; 4]; 3] = [[0; 4]; 3];
    for (p_idx, &comp) in prefix3.iter().enumerate() {
        let le = comp.to_le_bytes();
        for b_i in 0..4 {
            let v = cs.alloc_witness(Fp::new(le[b_i] as u32));
            enforce_byte(&mut cs, id_byte, v);
            prefix_le[p_idx][b_i] = v;
        }
    }
    enforce_purpose_hardened_le4(&mut cs, &prefix_le[0], purpose);
    enforce_hardened_le4(&mut cs, id_byte, &prefix_le[1]);
    enforce_hardened_le4(&mut cs, id_byte, &prefix_le[2]);

    let computed_c = gadget_single_path_commitment(&mut cs, &mut sha_sched, id_byte, &prefix_le);
    for i in 0..32 {
        cs.enforce_eq(LinearComb::var(computed_c[i]), LinearComb::var(pub_vars[20 + i]));
    }

    let (k3, c3) = gadget_master_and_3_hardened(
        &mut cs, &mut sha_sched, id_byte, id_hmac_xor, &seed_vars, &prefix_le,
    );

    enforce_claim_v3_header(&mut cs, &pub_vars, flags, lane, purpose, 1);
    if let Some(secp_tids) = secp_tids_opt {
        let p3 = gadget_fixed_base_mul_add(&mut cs, secp_tids, g_table, None, &k3);
        let (p3_pref, p3_x_be) = compress_secp_point(&mut cs, id_byte, secp_tids.id_u11, &p3);
        cs.enforce_eq(LinearComb::var(p3_pref), LinearComb::var(pub_vars[52]));
        for i in 0..32 {
            cs.enforce_eq(LinearComb::var(p3_x_be[i]), LinearComb::var(pub_vars[53 + i]));
        }
        for i in 0..32 {
            cs.enforce_eq(LinearComb::var(c3[i]), LinearComb::var(pub_vars[85 + i]));
        }
    } else {
        let k3_be = le_limbs_to_be32(&k3);
        for i in 0..32 {
            cs.enforce_eq(LinearComb::var(k3_be[i]), LinearComb::var(pub_vars[52 + i]));
        }
        for i in 0..32 {
            cs.enforce_eq(LinearComb::var(c3[i]), LinearComb::var(pub_vars[84 + i]));
        }
    }

    sha_sched.allocate_blind_rows(&mut cs, None);
    cs.sha_bitgkr = sha_sched;
    (cs, journal, pub_inputs_fp)
}

// ============================================================================
// Unified Verifier Circuit Structure Builder (Never Touches Real Secret!)
// ============================================================================

/// Build ONLY the public R1CS + LogUp + Bit-GKR circuit structure for ANY lane using fixed dummy
/// placeholders (NEVER touches any real seed or private derivation path!).
pub fn build_verifier_lane_circuit_structure(
    lane: StatementLane,
    seed_len: usize,
    claim_version: u32,
    purpose: u32,
    batch_n: u32,
    has_spend_v2: bool,
    g_table: &WindowedGTable8,
) -> ConstraintSystem {
    assert!((16..=64).contains(&seed_len), "BIP-32 seed length must be in 16..=64 bytes");
    let dummy_seed = vec![0x11u8; seed_len];
    let dummy_v2 = SpendBindingV2 {
        sighash_digest: [0u8; 32],
        sighash_type: 0,
        input_index: 0,
    };
    let spend_opt = if has_spend_v2 || claim_version == 2 {
        Some(&dummy_v2)
    } else {
        None
    };
    let p0 = purpose | HARDENED;
    let dummy_prefix3 = [p0, HARDENED, HARDENED];
    let dummy_path5 = [p0, HARDENED, HARDENED, 0, 0];

    match lane {
        StatementLane::Bip86 => {
            let (cs, _, _) = build_full_bip86_r1cs_with_binding(&dummy_seed, &dummy_path5, spend_opt, g_table);
            cs
        }
        StatementLane::Bip44 | StatementLane::Bip49 | StatementLane::Bip84 => {
            let (cs, _, _) = build_legacy_bip32_r1cs(&dummy_seed, &dummy_path5, lane, spend_opt, g_table);
            cs
        }
        StatementLane::BatchBip86
        | StatementLane::BatchBip44
        | StatementLane::BatchBip49
        | StatementLane::BatchBip84 => {
            assert!(batch_n >= 1, "batch_n must be >= 1");
            let leaves: Vec<(u32, u32)> = (0..batch_n).map(|i| (0, i)).collect();
            let (cs, _, _, _) = build_batch_bip32_r1cs(&dummy_seed, &dummy_prefix3, &leaves, lane, spend_opt, g_table);
            cs
        }
        StatementLane::ReducedLeafScalar => {
            let (cs, _, _) = build_reduced_leaf_scalar_r1cs(&dummy_seed, &dummy_path5, purpose, spend_opt, g_table);
            cs
        }
        StatementLane::ReducedHardenedXpriv => {
            let (cs, _, _) = build_reduced_hardened_r1cs(&dummy_seed, &dummy_prefix3, purpose, false, spend_opt, g_table);
            cs
        }
        StatementLane::ReducedHardenedXpub => {
            let (cs, _, _) = build_reduced_hardened_r1cs(&dummy_seed, &dummy_prefix3, purpose, true, spend_opt, g_table);
            cs
        }
    }
}

// ============================================================================
// Plaintext Post-STARK Verifier Helpers (Hash160, ScriptPubKey, Reduced EC)
// ============================================================================

/// Compute `(hash160(P5), scriptPubKey)` in plaintext from a STARK-proven 33-byte compressed pubkey.
pub fn derive_legacy_script_from_pubkey33(purpose: u32, pubkey33: &[u8; 33]) -> ([u8; 20], Vec<u8>) {
    (hash160(pubkey33), legacy_script_pubkey(purpose, pubkey33))
}

/// Decompress a 33-byte compressed `secp256k1` pubkey in plaintext (used for `hardened-xpub` verification).
pub fn decompress_secp256k1_pubkey33(pk: &[u8; 33]) -> Result<AffinePoint, String> {
    if pk[0] != 0x02 && pk[0] != 0x03 {
        return Err("invalid compressed pubkey prefix (expected 0x02 or 0x03)".into());
    }
    let mut x_be = [0u8; 32];
    x_be.copy_from_slice(&pk[1..33]);
    let x = U256::from_be_bytes(&x_be);
    if !x.lt(&crate::secp256k1::SECP_P) {
        return Err("compressed pubkey x >= secp256k1 p".into());
    }
    // y^2 = x^3 + 7 mod p; since p ≡ 3 (mod 4), sqrt = (y^2)^((p+1)/4) mod p
    let x2 = crate::secp256k1::fp_mul(x, x);
    let x3 = crate::secp256k1::fp_mul(x2, x);
    let rhs = crate::secp256k1::fp_add(x3, U256([7, 0, 0, 0]));
    // (p + 1) / 4 = 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff0c
    let exp = U256([
        0xffffffff_bfffff0c,
        0xffffffff_ffffffff,
        0xffffffff_ffffffff,
        0x3fffffff_ffffffff,
    ]);
    let mut y = U256::ONE;
    let mut base = rhs;
    for limb in 0..4 {
        for bit in 0..64 {
            if (exp.0[limb] >> bit) & 1 == 1 {
                y = crate::secp256k1::fp_mul(y, base);
            }
            base = crate::secp256k1::fp_mul(base, base);
        }
    }
    if crate::secp256k1::fp_mul(y, y) != rhs {
        return Err("compressed pubkey x is not on secp256k1 curve".into());
    }
    let want_odd = pk[0] == 0x03;
    let is_odd = (y.0[0] & 1) == 1;
    if is_odd != want_odd {
        y = crate::secp256k1::fp_neg(y);
    }
    Ok(AffinePoint { x, y })
}

/// Plaintext verifier derivation for post-ECC-disabled `leaf-scalar` (`k5 -> P5` and Taproot `x(Q)`).
pub fn derive_plaintext_from_leaf_scalar(k5_be: &[u8; 32], purpose: u32) -> Result<([u8; 33], [u8; 32], Option<Vec<u8>>), String> {
    let k5 = U256::from_be_bytes(k5_be);
    if k5.is_zero() || !k5.lt(&SECP_N) {
        return Err("leaf-scalar k5 out of valid secp256k1 range (0 < k5 < n)".into());
    }
    let p5 = scalar_mul_ref(k5, SECP_G).ok_or("k5*G is point at infinity")?;
    let p5_comp = p5.ser_compressed();
    let (p_even, _) = p5.normalize_even_y();
    let tweak_bytes = tagged_hash_taptweak_fast(taptweak_midstate(), &p_even.x.to_be_bytes());
    let tweak_t = U256::from_be_bytes(&tweak_bytes);
    if !tweak_t.lt(&SECP_N) {
        return Err("taptweak scalar >= n".into());
    }
    let t_g = scalar_mul_ref(tweak_t, SECP_G).ok_or("t*G is infinity")?;
    let q = point_add_ref(Some(p_even), Some(t_g)).ok_or("P_even + t*G is infinity")?;
    let spk = if matches!(purpose, 44 | 49 | 84) {
        Some(legacy_script_pubkey(purpose, &p5_comp))
    } else {
        None
    };
    Ok((p5_comp, q.x.to_be_bytes(), spk))
}

/// Plaintext verifier derivation from post-ECC-disabled `hardened-xpriv` (`(k3, c3)`) or
/// `hardened-xpub` (`(P3, c3)`) to unhardened `(change, index)` leaf (`P5`, Taproot `x(Q)`).
/// Fully panic-free on untrusted payloads!
pub fn derive_plaintext_from_hardened(
    lane: StatementLane,
    payload: &[u8],
    change: u32,
    index: u32,
) -> Result<([u8; 33], [u8; 32]), String> {
    if change > 1 || index >= HARDENED {
        return Err("unhardened derivation requires change in {0, 1} and index < 2^31".into());
    }
    let p5 = match lane {
        StatementLane::ReducedHardenedXpriv => {
            if payload.len() != 64 {
                return Err("hardened-xpriv payload must be 64 bytes".into());
            }
            let k3 = U256::from_be_bytes(&payload[0..32].try_into().unwrap());
            let c3: [u8; 32] = payload[32..64].try_into().unwrap();
            if k3.is_zero() || !k3.lt(&SECP_N) {
                return Err("hardened-xpriv k3 out of range".into());
            }
            let (k4, _, c4) = try_ckdpriv_unhardened_ref(k3, &c3, change)?;
            let (_, p5, _) = try_ckdpriv_unhardened_ref(k4, &c4, index)?;
            p5
        }
        StatementLane::ReducedHardenedXpub => {
            if payload.len() != 65 {
                return Err("hardened-xpub payload must be 65 bytes".into());
            }
            let p3_bytes: [u8; 33] = payload[0..33].try_into().unwrap();
            let c3: [u8; 32] = payload[33..65].try_into().unwrap();
            let p3 = decompress_secp256k1_pubkey33(&p3_bytes)?;
            let (p4, c4) = try_ckdpub_unhardened_ref(p3, &c3, change)?;
            let (p5, _) = try_ckdpub_unhardened_ref(p4, &c4, index)?;
            p5
        }
        _ => return Err("expected hardened-xpriv or hardened-xpub lane".into()),
    };
    let p5_comp = p5.ser_compressed();
    let (p_even, _) = p5.normalize_even_y();
    let tweak_bytes = tagged_hash_taptweak_fast(taptweak_midstate(), &p_even.x.to_be_bytes());
    let tweak_t = U256::from_be_bytes(&tweak_bytes);
    if !tweak_t.lt(&SECP_N) {
        return Err("taptweak scalar >= secp256k1 order n".into());
    }
    let t_g = scalar_mul_ref(tweak_t, SECP_G).ok_or("t*G is infinity")?;
    let q = point_add_ref(Some(p_even), Some(t_g)).ok_or("P_even + t*G is infinity")?;
    Ok((p5_comp, q.x.to_be_bytes()))
}

/// Recompute canonical `outputs_merkle_root` directly from a Claim v3 journal's outputs payload!
pub fn claim_v3_outputs_merkle_root(lane: StatementLane, batch_n: u32, payload: &[u8]) -> Result<[u8; 32], String> {
    let item_len = lane.output_item_bytes();
    if payload.len() != (batch_n as usize) * item_len {
        return Err(format!(
            "Claim v3 outputs payload len {} != batch_n({}) * item_len({})",
            payload.len(),
            batch_n,
            item_len
        ));
    }
    let slices: Vec<&[u8]> = payload.chunks_exact(item_len).collect();
    Ok(compute_outputs_merkle_root(&slices))
}
