//! Standalone `prove` and `verify` CLI for `bip32-pq-opt` (Zero External Dependencies!).
//!
//! Supports:
//! - Claim v1 (exact 72-byte `roasbeef/bip32-pq-zkp` journal)
//! - Claim v2 (112-byte BIP-341 Taproot spend-bound journal with `sighash_digest`, `sighash_type`, `input_index`)
//! - `claim.json` artifact schema compatible with `roasbeef/bip32-pq-zkp/docs/claim.md`
//! - Strict security-profile validation in `verify` (re-checks Lean 4 WHIR soundness bounds on every round!)

use crate::bip32::{
    StatementLane, CLAIM_V3_FLAG_BATCH, CLAIM_V3_FLAG_FULL_ZK, CLAIM_V3_FLAG_POST_ECC_REDUCED,
    CLAIM_V3_FLAG_SPEND_V2, HARDENED,
};
use crate::bip86_full_circuit::{build_full_bip86_r1cs_with_binding, SpendBindingV2};
use crate::gadget_sha::sp8_u32;
use crate::koala::{Fp, Fp5, Fp6, Fp7};
use crate::lanes::{
    build_batch_bip32_r1cs, build_legacy_bip32_r1cs, build_reduced_hardened_r1cs,
    build_reduced_leaf_scalar_r1cs, build_verifier_lane_circuit_structure,
    claim_v3_outputs_merkle_root, derive_legacy_script_from_pubkey33,
    derive_plaintext_from_hardened, derive_plaintext_from_leaf_scalar,
};
use crate::rng::zeroize_bytes;
use crate::secp256k1::WindowedGTable8;
use crate::sha_bitgkr::{
    eval_b1_fp, eval_b2_fp, eval_r8_fp, gate_ch_fp, gate_maj_fp, gate_xor3_fp,
};
use crate::spartan_whir::{
    auto_whir_single_config, spartan_whir_prove, spartan_whir_verify, spartan_whir_verify_vk,
    zk_required_log_w_for_deg, zk_required_log_w_for_vk,
};
use crate::vk::VerifierKey;
use crate::whir_opt::{
    bchks25_line_num48_dec, isqrt_ceil_u64, min_queries_exact, round_soundness_margin,
    strict_qrom_spec_for, validate_zero_gap_spec, QramModel, Regime, SecurityModel,
    ZeroGapProtocolSpec, ZeroGapWhirRound, LOGUP_DENOM_BOUND,
};
use crate::whir_pcs::{validate_whir_config, StrictSksSchedule, WhirConfig};
use std::collections::HashMap;
use std::fs;
use std::process;
use std::time::Instant;

const SOTA_SUCCINCT_SEAL_BYTES: f64 = 222_668.0;

#[derive(Clone, Copy, Debug)]
enum ProfileKind {
    Legacy {
        regime: Regime,
        model: SecurityModel,
        target_bits: u32,
        digest_bytes: usize,
    },
    StrictZeroGap {
        work_bits: u32,
        depth_cap_bits: u32,
        qram_model: QramModel,
        digest_bytes: usize,
        ext_gkr: u32,
    },
}

#[derive(Clone, Copy, Debug)]
struct ProfileSpec {
    name: &'static str,
    description: &'static str,
    kind: ProfileKind,
}

fn parse_profile(name: &str) -> Result<ProfileSpec, String> {
    match name {
        "pq100-strict" | "strict100" | "strict-100b" => Ok(ProfileSpec {
            name: "pq100-strict",
            description: "100-bit Strict End-to-End Unbounded-Depth QROM (Mixed Fp6+Fp7, 10-Part Explicit BCHKS25, 144b SKS-FS K=16, H_23 Multi-Coset, 256b SHA-256, S<=2^56)",
            kind: ProfileKind::StrictZeroGap {
                work_bits: 100,
                depth_cap_bits: 100,
                qram_model: QramModel::MemoryBounded56,
                digest_bytes: 32,
                ext_gkr: 6,
            },
        }),
        "nist64" | "nist64-q88" => Ok(ProfileSpec {
            name: "nist64",
            description: "100-bit Strict End-to-End NIST MAXDEPTH=2^64 QROM (Mixed Fp5+Fp6, 10-Part Explicit BCHKS25, 144b SKS-FS K=1, H_23 Multi-Coset, 256b SHA-256, S<=2^88)",
            kind: ProfileKind::StrictZeroGap {
                work_bits: 100,
                depth_cap_bits: 64,
                qram_model: QramModel::NistMaxDepth64Qram(88),
                digest_bytes: 32,
                ext_gkr: 5,
            },
        }),
        "nist64-224" | "nist64-sha224" => Ok(ProfileSpec {
            name: "nist64-224",
            description: "100-bit Strict End-to-End NIST MAXDEPTH=2^64 QROM (Mixed Fp5+Fp6, 10-Part Explicit BCHKS25, 144b SKS-FS K=1, H_23 Multi-Coset, 224b digest, S<=2^56)",
            kind: ProfileKind::StrictZeroGap {
                work_bits: 100,
                depth_cap_bits: 64,
                qram_model: QramModel::NistMaxDepth64Qram(56),
                digest_bytes: 28,
                ext_gkr: 5,
            },
        }),
        "pq100" | "pq100-johnson" => Ok(ProfileSpec {
            name: "pq100",
            description: "100-bit Joint-Grover QROM STIR + Johnson Bound over Fp5 (256-bit SHA-256)",
            kind: ProfileKind::Legacy {
                regime: Regime::JohnsonBound,
                model: SecurityModel::QuantumQROM,
                target_bits: 100,
                digest_bytes: 32,
            },
        }),
        "cl128" | "cl128-johnson" => Ok(ProfileSpec {
            name: "cl128",
            description: "128-bit Classical ROM Provable Johnson Bound over Fp5 (256-bit SHA-256)",
            kind: ProfileKind::Legacy {
                regime: Regime::JohnsonBound,
                model: SecurityModel::ClassicalROM,
                target_bits: 128,
                digest_bytes: 32,
            },
        }),
        "cap128" | "cl128-capacity" => Ok(ProfileSpec {
            name: "cap128",
            description: "128-bit Classical ROM Capacity Bound over Fp5 (192-bit SHA-256)",
            kind: ProfileKind::Legacy {
                regime: Regime::CapacityBound,
                model: SecurityModel::ClassicalROM,
                target_bits: 128,
                digest_bytes: 24,
            },
        }),
        _ => Err(format!(
            "unknown profile '{}' (expected one of: pq100-strict, nist64, nist64-224, pq100, cl128, cap128)",
            name
        )),
    }
}

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

fn parse_hex(s: &str) -> Result<Vec<u8>, String> {
    let clean: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    let hex = clean.strip_prefix("0x").unwrap_or(&clean);
    if hex.len() % 2 != 0 {
        return Err("hex string must have even length".into());
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for i in (0..hex.len()).step_by(2) {
        let byte = u8::from_str_radix(&hex[i..i + 2], 16)
            .map_err(|_| format!("invalid hex byte '{}'", &hex[i..i + 2]))?;
        out.push(byte);
    }
    Ok(out)
}

/// Parse a standard 5-hop BIP-32 path `m/purpose'/coin'/acct'/change/index` (`purpose ∈ {44, 49, 84, 86}`).
fn parse_bip32_5hop_path(path_str: &str, expected_purpose: Option<u32>) -> Result<([u32; 5], u32), String> {
    let trimmed = path_str.trim();
    let body = trimmed
        .strip_prefix("m/")
        .or_else(|| trimmed.strip_prefix("M/"))
        .ok_or_else(|| format!("path '{}' must start with 'm/'", path_str))?;
    let parts: Vec<&str> = body.split('/').collect();
    if parts.len() != 5 {
        return Err(format!(
            "5-hop path must have 5 components m/purpose'/coin'/acct'/change/idx, got {}",
            parts.len()
        ));
    }
    let mut out = [0u32; 5];
    for (i, part) in parts.iter().enumerate() {
        let (num_s, hard) = if let Some(s) = part.strip_suffix('\'').or_else(|| part.strip_suffix('h')) {
            (s, true)
        } else {
            (*part, false)
        };
        let v: u32 = num_s
            .parse()
            .map_err(|_| format!("invalid path integer '{}'", part))?;
        if v >= HARDENED {
            return Err(format!("path index {} exceeds 2^31 - 1", v));
        }
        out[i] = if hard { v | HARDENED } else { v };
    }
    if (out[0] & HARDENED) == 0 {
        return Err("path component 0 (purpose') must be hardened".into());
    }
    let purpose = out[0] & !HARDENED;
    if !matches!(purpose, 44 | 49 | 84 | 86) {
        return Err(format!("unsupported BIP-32 purpose {}' (expected 44', 49', 84', or 86')", purpose));
    }
    if let Some(exp) = expected_purpose {
        if purpose != exp {
            return Err(format!("lane requires purpose {}', got {}'", exp, purpose));
        }
    }
    if (out[1] & HARDENED) == 0 || (out[2] & HARDENED) == 0 {
        return Err("coin' and account' components must be hardened".into());
    }
    if out[3] > 1 {
        return Err("change component must be in {0, 1}".into());
    }
    if (out[4] & HARDENED) != 0 {
        return Err("address index component must be unhardened".into());
    }
    Ok((out, purpose))
}

/// Parse a 3-hop hardened account prefix `m/purpose'/coin'/acct'` (also accepts a 5-hop path and takes first 3 hops).
fn parse_bip32_prefix3(path_str: &str, expected_purpose: Option<u32>) -> Result<([u32; 3], u32), String> {
    let trimmed = path_str.trim();
    let body = trimmed
        .strip_prefix("m/")
        .or_else(|| trimmed.strip_prefix("M/"))
        .ok_or_else(|| format!("prefix '{}' must start with 'm/'", path_str))?;
    let parts: Vec<&str> = body.split('/').collect();
    if parts.len() != 3 && parts.len() != 5 {
        return Err(format!(
            "hardened prefix must have 3 components m/purpose'/coin'/acct' (or 5-hop path), got {}",
            parts.len()
        ));
    }
    let mut out = [0u32; 3];
    for (i, part) in parts.iter().take(3).enumerate() {
        let (num_s, hard) = if let Some(s) = part.strip_suffix('\'').or_else(|| part.strip_suffix('h')) {
            (s, true)
        } else {
            (*part, false)
        };
        let v: u32 = num_s
            .parse()
            .map_err(|_| format!("invalid path integer '{}'", part))?;
        if v >= HARDENED || !hard {
            return Err(format!("prefix component {} ('{}') must be hardened < 2^31", i, part));
        }
        out[i] = v | HARDENED;
    }
    let purpose = out[0] & !HARDENED;
    if !matches!(purpose, 44 | 49 | 84 | 86) {
        return Err(format!("unsupported BIP-32 purpose {}' (expected 44', 49', 84', or 86')", purpose));
    }
    if let Some(exp) = expected_purpose {
        if purpose != exp {
            return Err(format!("lane requires purpose {}', got {}'", exp, purpose));
        }
    }
    Ok((out, purpose))
}

/// Parse comma-separated `(change/index)` batch leaf specs, e.g. `"0/0,1/0,0/5,1/12"`.
fn parse_batch_leaves(spec: &str) -> Result<Vec<(u32, u32)>, String> {
    let mut out = Vec::new();
    for tok in spec.split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
        let parts: Vec<&str> = tok.split('/').collect();
        if parts.len() != 2 {
            return Err(format!("invalid batch leaf '{}' (expected 'change/index')", tok));
        }
        let ch: u32 = parts[0].parse().map_err(|_| format!("invalid change '{}'", parts[0]))?;
        let idx: u32 = parts[1].parse().map_err(|_| format!("invalid index '{}'", parts[1]))?;
        if ch > 1 || idx >= HARDENED {
            return Err(format!("leaf ({}/{}) out of range (change in 0..=1, index < 2^31)", ch, idx));
        }
        out.push((ch, idx));
    }
    if out.is_empty() {
        return Err("--batch-leaves must contain at least one change/index pair".into());
    }
    Ok(out)
}

fn format_u32_array(xs: &[u32]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn format_u64_array(xs: &[u64]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn format_usize_array(xs: &[usize]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn render_claim_json(
    profile: ProfileSpec,
    lane: StatementLane,
    purpose: u32,
    batch_n: u32,
    claim_version: u32,
    claim_flags: u32,
    seed_len_bytes: usize,
    vk_hash: &[u8; 32],
    journal: &[u8],
    spend_v2: Option<&SpendBindingV2>,
    proof_bytes: usize,
    logup_denom: u64,
    cfg: &WhirConfig,
) -> String {
    let journal_hex = to_hex(journal);
    let (prover_sys, enc) = if cfg.sks.is_some() {
        (
            "bip32-pq-opt/zk-spartan-bitgkr-whir-mixed-sks-v7",
            "raw-zk-spartan-bitgkr-whir-mixed-sks-v7",
        )
    } else {
        (
            "bip32-pq-opt/zk-spartan-bitgkr-whir-fp5-v7",
            "raw-zk-spartan-bitgkr-whir-fp5-v7",
        )
    };

    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"schema_version\": {},\n", claim_version));
    s.push_str(&format!("  \"prover_system\": \"{}\",\n", prover_sys));
    s.push_str(&format!("  \"security_profile\": \"{}\",\n", profile.name));
    s.push_str(&format!("  \"security_description\": \"{}\",\n", profile.description));
    s.push_str(&format!("  \"claim_version\": {},\n", claim_version));
    s.push_str(&format!("  \"claim_flags\": {},\n", claim_flags));
    if claim_version <= 2 {
        let taproot_key = to_hex(&journal[8..40]);
        let path_commit = to_hex(&journal[40..72]);
        s.push_str("  \"require_bip86\": true,\n");
        s.push_str(&format!("  \"seed_len_bytes\": {},\n", seed_len_bytes));
        s.push_str(&format!("  \"vk_sha256\": \"{}\",\n", to_hex(vk_hash)));
        s.push_str(&format!("  \"taproot_output_key\": \"{}\",\n", taproot_key));
        s.push_str(&format!("  \"path_commitment\": \"{}\",\n", path_commit));
    } else {
        let out_len = (batch_n as usize) * lane.output_item_bytes();
        let path_commit = to_hex(&journal[20..52]);
        let payload = &journal[52..52 + out_len];
        let out_root = claim_v3_outputs_merkle_root(lane, batch_n, payload)
            .expect("internal error: invalid Claim v3 outputs payload");
        s.push_str(&format!("  \"lane\": \"{}\",\n", lane.cli_name()));
        s.push_str(&format!("  \"lane_id\": {},\n", lane as u32));
        s.push_str(&format!("  \"purpose\": {},\n", purpose));
        s.push_str(&format!("  \"batch_n\": {},\n", batch_n));
        s.push_str(&format!(
            "  \"post_ecc_disabled_reduced\": {},\n",
            if lane.is_reduced() { "true" } else { "false" }
        ));
        s.push_str(&format!("  \"seed_len_bytes\": {},\n", seed_len_bytes));
        s.push_str(&format!("  \"vk_sha256\": \"{}\",\n", to_hex(vk_hash)));
        s.push_str(&format!("  \"path_commitment\": \"{}\",\n", path_commit));
        s.push_str(&format!("  \"outputs_merkle_root\": \"{}\",\n", to_hex(&out_root)));
        s.push_str(&format!("  \"outputs_payload_hex\": \"{}\",\n", to_hex(payload)));
        match lane {
            StatementLane::Bip44 | StatementLane::Bip49 | StatementLane::Bip84 => {
                let pk33: [u8; 33] = payload.try_into().unwrap();
                let (h160, spk) = derive_legacy_script_from_pubkey33(purpose, &pk33);
                s.push_str(&format!("  \"compressed_pubkey_hex\": \"{}\",\n", to_hex(&pk33)));
                s.push_str(&format!("  \"hash160_hex\": \"{}\",\n", to_hex(&h160)));
                s.push_str(&format!("  \"script_pubkey_hex\": \"{}\",\n", to_hex(&spk)));
            }
            StatementLane::ReducedLeafScalar => {
                let k5: [u8; 32] = payload.try_into().unwrap();
                let (p5, qx, spk_opt) = derive_plaintext_from_leaf_scalar(&k5, purpose)
                    .expect("internal error: valid leaf scalar");
                s.push_str(&format!("  \"leaf_scalar_hex\": \"{}\",\n", to_hex(&k5)));
                s.push_str(&format!("  \"derived_pubkey_hex\": \"{}\",\n", to_hex(&p5)));
                if purpose == 86 {
                    s.push_str(&format!("  \"derived_taproot_output_key\": \"{}\",\n", to_hex(&qx)));
                } else if let Some(spk) = spk_opt {
                    s.push_str(&format!("  \"derived_script_pubkey_hex\": \"{}\",\n", to_hex(&spk)));
                }
            }
            StatementLane::ReducedHardenedXpriv => {
                s.push_str(&format!("  \"account_xpriv_key_hex\": \"{}\",\n", to_hex(&payload[0..32])));
                s.push_str(&format!("  \"account_chain_code_hex\": \"{}\",\n", to_hex(&payload[32..64])));
            }
            StatementLane::ReducedHardenedXpub => {
                s.push_str(&format!("  \"account_xpub_key_hex\": \"{}\",\n", to_hex(&payload[0..33])));
                s.push_str(&format!("  \"account_chain_code_hex\": \"{}\",\n", to_hex(&payload[33..65])));
            }
            _ => {}
        }
    }
    if let Some(v2) = spend_v2 {
        s.push_str(&format!("  \"sighash_digest\": \"{}\",\n", to_hex(&v2.sighash_digest)));
        s.push_str(&format!("  \"sighash_type\": {},\n", v2.sighash_type));
        s.push_str(&format!("  \"input_index\": {},\n", v2.input_index));
    }
    s.push_str(&format!("  \"journal_hex\": \"{}\",\n", journal_hex));
    s.push_str(&format!("  \"journal_size_bytes\": {},\n", journal.len()));
    s.push_str(&format!("  \"proof_seal_bytes\": {},\n", proof_bytes));
    s.push_str(&format!("  \"receipt_encoding\": \"{}\",\n", enc));
    s.push_str(&format!("  \"whir_num_vars\": {},\n", cfg.num_vars));
    s.push_str(&format!("  \"whir_digest_bytes\": {},\n", cfg.digest_bytes));
    s.push_str(&format!("  \"whir_ood_samples\": {},\n", cfg.ood_samples));
    s.push_str(&format!("  \"whir_fold_ks\": {},\n", format_u32_array(&cfg.fold_ks)));
    s.push_str(&format!("  \"whir_inv_rate_log2s\": {},\n", format_u32_array(&cfg.inv_rate_log2s)));
    s.push_str(&format!("  \"whir_queries\": {},\n", format_usize_array(&cfg.queries)));
    if let Some(ref sks) = cfg.sks {
        let flat_fold_ts: Vec<u64> = sks.fold_ts.iter().flat_map(|v| v.iter().copied()).collect();
        s.push_str(&format!("  \"whir_pow_bits\": {},\n", format_u32_array(&cfg.pow_bits)));
        s.push_str(&format!("  \"whir_sks_logup_denom\": {},\n", logup_denom));
        s.push_str(&format!("  \"whir_sks_ext_gkr\": {},\n", sks.ext_gkr_deg));
        s.push_str(&format!("  \"whir_sks_ext_pcs\": {},\n", sks.ext_pcs_deg));
        s.push_str(&format!("  \"whir_sks_sc9_t\": {},\n", sks.sc9_t));
        s.push_str(&format!("  \"whir_sks_sc5_t\": {},\n", sks.sc5_t));
        s.push_str(&format!("  \"whir_sks_sc3_t\": {},\n", sks.sc3_t));
        s.push_str(&format!("  \"whir_sks_sc2_gkr_t\": {},\n", sks.sc2_gkr_t));
        s.push_str(&format!("  \"whir_sks_sc2_pcs_t\": {},\n", sks.sc2_pcs_t));
        s.push_str(&format!("  \"whir_sks_logup_t\": {},\n", sks.logup_t));
        s.push_str(&format!("  \"whir_sks_batch_t\": {},\n", sks.batch_t));
        s.push_str(&format!("  \"whir_sks_dom_base_log2s\": {},\n", format_u32_array(&sks.dom_base_log2s)));
        s.push_str(&format!("  \"whir_sks_coset_counts\": {},\n", format_usize_array(&sks.coset_counts)));
        s.push_str(&format!("  \"whir_sks_bchks_ms\": {},\n", format_u32_array(&sks.bchks_ms)));
        s.push_str(&format!("  \"whir_sks_fold_ts\": {},\n", format_u64_array(&flat_fold_ts)));
        s.push_str(&format!("  \"whir_sks_shift_ts\": {},\n", format_u64_array(&sks.shift_ts)));
        s.push_str(&format!("  \"whir_sks_query_t_effs\": {},\n", format_u64_array(&sks.query_t_effs)));
        s.push_str(&format!("  \"whir_sks_k_branches\": {},\n", format_u32_array(&sks.k_branches)));
        s.push_str(&format!("  \"whir_sks_query_p_pows\": {}\n", format_u64_array(&sks.query_p_pows)));
    } else {
        s.push_str(&format!("  \"whir_pow_bits\": {}\n", format_u32_array(&cfg.pow_bits)));
    }
    s.push_str("}\n");
    s
}

/// Strict zero-dependency flat JSON object parser (supports strings, booleans, integers, and flat integer arrays).
/// Rejects malformed syntax, duplicate keys, embedded key spoofing inside string values, and trailing junk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum JsonVal {
    Str(String),
    Bool(bool),
    Num(String),
    Array(Vec<String>),
}

pub(crate) fn parse_flat_json_object(input: &str) -> Result<HashMap<String, JsonVal>, String> {
    let bytes = input.as_bytes();
    let mut i = 0usize;

    let skip_ws = |idx: &mut usize| {
        while *idx < bytes.len() && bytes[*idx].is_ascii_whitespace() {
            *idx += 1;
        }
    };

    let parse_str = |idx: &mut usize| -> Result<String, String> {
        if *idx >= bytes.len() || bytes[*idx] != b'"' {
            return Err("claim.json: expected '\"'".into());
        }
        *idx += 1;
        let mut out = String::new();
        while *idx < bytes.len() {
            let b = bytes[*idx];
            *idx += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if *idx >= bytes.len() {
                    return Err("claim.json: unterminated escape".into());
                }
                let esc = bytes[*idx];
                *idx += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => return Err(format!("claim.json: unsupported escape '\\{}'", esc as char)),
                }
            } else if b < 0x20 {
                return Err("claim.json: unescaped control character in string".into());
            } else {
                out.push(b as char);
            }
        }
        Err("claim.json: unterminated string".into())
    };

    let parse_num = |idx: &mut usize| -> Result<String, String> {
        let start = *idx;
        if *idx < bytes.len() && bytes[*idx] == b'-' {
            *idx += 1;
        }
        let digits_start = *idx;
        while *idx < bytes.len() && bytes[*idx].is_ascii_digit() {
            *idx += 1;
        }
        if *idx == digits_start {
            return Err("claim.json: expected integer".into());
        }
        Ok(input[start..*idx].to_string())
    };

    skip_ws(&mut i);
    if i >= bytes.len() || bytes[i] != b'{' {
        return Err("claim.json: expected top-level '{'".into());
    }
    i += 1;

    let mut map = HashMap::new();
    skip_ws(&mut i);
    if i < bytes.len() && bytes[i] == b'}' {
        i += 1;
        skip_ws(&mut i);
        if i != bytes.len() {
            return Err("claim.json: trailing content after '}'".into());
        }
        return Ok(map);
    }

    loop {
        skip_ws(&mut i);
        let key = parse_str(&mut i)?;
        if map.contains_key(&key) {
            return Err(format!("claim.json: duplicate key '{}'", key));
        }
        skip_ws(&mut i);
        if i >= bytes.len() || bytes[i] != b':' {
            return Err(format!("claim.json: expected ':' after key '{}'", key));
        }
        i += 1;
        skip_ws(&mut i);
        if i >= bytes.len() {
            return Err(format!("claim.json: unexpected eof reading value for '{}'", key));
        }
        let val = match bytes[i] {
            b'"' => JsonVal::Str(parse_str(&mut i)?),
            b'[' => {
                i += 1;
                let mut items = Vec::new();
                skip_ws(&mut i);
                if i < bytes.len() && bytes[i] == b']' {
                    i += 1;
                } else {
                    loop {
                        skip_ws(&mut i);
                        items.push(parse_num(&mut i)?);
                        skip_ws(&mut i);
                        if i < bytes.len() && bytes[i] == b',' {
                            i += 1;
                            continue;
                        }
                        if i < bytes.len() && bytes[i] == b']' {
                            i += 1;
                            break;
                        }
                        return Err(format!("claim.json: expected ',' or ']' in array '{}'", key));
                    }
                }
                JsonVal::Array(items)
            }
            b't' => {
                if input[i..].starts_with("true") {
                    i += 4;
                    JsonVal::Bool(true)
                } else {
                    return Err(format!("claim.json: invalid literal for '{}'", key));
                }
            }
            b'f' => {
                if input[i..].starts_with("false") {
                    i += 5;
                    JsonVal::Bool(false)
                } else {
                    return Err(format!("claim.json: invalid literal for '{}'", key));
                }
            }
            b'-' | b'0'..=b'9' => JsonVal::Num(parse_num(&mut i)?),
            c => return Err(format!("claim.json: unexpected value token '{}' for '{}'", c as char, key)),
        };
        map.insert(key, val);

        skip_ws(&mut i);
        if i < bytes.len() && bytes[i] == b',' {
            i += 1;
            continue;
        }
        if i < bytes.len() && bytes[i] == b'}' {
            i += 1;
            break;
        }
        return Err("claim.json: expected ',' or '}'".into());
    }

    skip_ws(&mut i);
    if i != bytes.len() {
        return Err("claim.json: trailing content after '}'".into());
    }
    Ok(map)
}

fn json_req_str(obj: &HashMap<String, JsonVal>, key: &str) -> Result<String, String> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) => Ok(s.clone()),
        Some(_) => Err(format!("claim.json: expected string for '{}'", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_req_u32(obj: &HashMap<String, JsonVal>, key: &str) -> Result<u32, String> {
    match obj.get(key) {
        Some(JsonVal::Num(s)) => s
            .parse::<u32>()
            .map_err(|_| format!("claim.json invalid u32 for '{}'", key)),
        Some(_) => Err(format!("claim.json: expected integer for '{}'", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_req_u32_vec(obj: &HashMap<String, JsonVal>, key: &str) -> Result<Vec<u32>, String> {
    match obj.get(key) {
        Some(JsonVal::Array(items)) => items
            .iter()
            .map(|t| {
                t.parse::<u32>()
                    .map_err(|_| format!("claim.json invalid array int '{}'", t))
            })
            .collect(),
        Some(_) => Err(format!("claim.json expected array for '{}'", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_opt_str(obj: &HashMap<String, JsonVal>, key: &str) -> Result<Option<String>, String> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(format!("claim.json: expected string for '{}'", key)),
        None => Ok(None),
    }
}

fn json_opt_bool(obj: &HashMap<String, JsonVal>, key: &str) -> Result<Option<bool>, String> {
    match obj.get(key) {
        Some(JsonVal::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(format!("claim.json: expected boolean for '{}'", key)),
        None => Ok(None),
    }
}

fn parse_cli_u32(val: &str, flag: &str) -> u32 {
    val.parse::<u32>().unwrap_or_else(|_| {
        eprintln!("error: invalid integer '{}' for {}", val, flag);
        process::exit(2);
    })
}

fn parse_cli_usize(val: &str, flag: &str) -> usize {
    val.parse::<usize>().unwrap_or_else(|_| {
        eprintln!("error: invalid integer '{}' for {}", val, flag);
        process::exit(2);
    })
}

fn json_req_u64(obj: &HashMap<String, JsonVal>, key: &str) -> Result<u64, String> {
    match obj.get(key) {
        Some(JsonVal::Num(s)) => s
            .parse::<u64>()
            .map_err(|_| format!("claim.json invalid u64 for '{}'", key)),
        Some(_) => Err(format!("claim.json: expected integer for '{}'", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_req_u64_vec(obj: &HashMap<String, JsonVal>, key: &str) -> Result<Vec<u64>, String> {
    match obj.get(key) {
        Some(JsonVal::Array(items)) => items
            .iter()
            .map(|t| {
                t.parse::<u64>()
                    .map_err(|_| format!("claim.json invalid array u64 '{}'", t))
            })
            .collect(),
        Some(_) => Err(format!("claim.json expected array for '{}'", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

/// Strictly verify that the WHIR / `SKS-FS` parameters in `claim.json` satisfy the exact Lean 4
/// soundness inequalities (either legacy Joint-Grover/Classical ROM OR the full 10-part Zero-Gap
/// Explicit `BCHKS25` Theorem 1.5 firewall) for the claimed security profile!
fn validate_whir_cfg_soundness(
    profile: ProfileSpec,
    cfg: &WhirConfig,
    expected_log_w: u32,
    logup_denom: u64,
    circuit_min_logup_denom: u64,
) -> Result<(), String> {
    validate_whir_config(cfg, expected_log_w as usize).map_err(|e| e.to_string())?;
    if cfg.num_vars != expected_log_w {
        return Err(format!("whir_num_vars {} != expected {}", cfg.num_vars, expected_log_w));
    }
    match profile.kind {
        ProfileKind::StrictZeroGap {
            work_bits,
            depth_cap_bits,
            qram_model,
            digest_bytes,
            ..
        } => {
            if logup_denom < circuit_min_logup_denom {
                return Err(format!(
                    "whir_sks_logup_denom {} < circuit actual (L+T) {}",
                    logup_denom, circuit_min_logup_denom
                ));
            }
            if cfg.digest_bytes < digest_bytes || cfg.digest_bytes > 32 {
                return Err(format!(
                    "whir_digest_bytes {} violates profile '{}' minimum {}",
                    cfg.digest_bytes, profile.name, digest_bytes
                ));
            }
            let sks = cfg
                .sks
                .as_ref()
                .ok_or_else(|| format!("profile '{}' requires StrictSksSchedule in claim.json", profile.name))?;
            let total_folded: u32 = cfg.fold_ks.iter().sum();
            let final_vars = cfg
                .num_vars
                .checked_sub(total_folded)
                .ok_or("sum(fold_ks) > num_vars")?;
            let mut rounds = Vec::with_capacity(cfg.fold_ks.len());
            for r in 0..cfg.fold_ks.len() {
                let cc = sks.coset_counts[r];
                let br = cfg.inv_rate_log2s[r];
                if br > 24 {
                    return Err(format!("round {} inv_rate_log2 {} exceeds 24", r, br));
                }
                let inv_r = (cc as u64) << br;
                rounds.push(ZeroGapWhirRound {
                    dom_base_log2: sks.dom_base_log2s[r],
                    coset_count: cc,
                    base_rate_log2: br,
                    sqrt_r_ceil: isqrt_ceil_u64(inv_r),
                    fold_k: cfg.fold_ks[r],
                    bchks_m: sks.bchks_ms[r],
                    fold_ts: sks.fold_ts[r].clone(),
                    shift_t: sks.shift_ts[r],
                    ood_samples: if r == 0 { 0 } else { cfg.ood_samples },
                    t_eff: sks.query_t_effs[r],
                    k_branches: sks.k_branches[r],
                    p_pow: sks.query_p_pows[r],
                    queries: cfg.queries[r],
                });
            }
            let spec = ZeroGapProtocolSpec {
                name: profile.name,
                work_bits,
                depth_cap_bits,
                c_num: 201,
                c_den: 100,
                log_w: cfg.num_vars,
                logup_denom,
                ext_gkr: sks.ext_gkr_deg,
                ext_pcs: sks.ext_pcs_deg,
                digest_bits: (cfg.digest_bytes as u32) * 8,
                qram_model,
                sc9_t: sks.sc9_t,
                sc5_t: sks.sc5_t,
                sc3_t: sks.sc3_t,
                sc2_gkr_t: sks.sc2_gkr_t,
                sc2_pcs_t: sks.sc2_pcs_t,
                logup_t: sks.logup_t,
                batch_t: sks.batch_t,
                final_vars,
                rounds,
            };
            validate_zero_gap_spec(&spec)?;
            Ok(())
        }
        ProfileKind::Legacy {
            regime,
            model,
            target_bits,
            digest_bytes,
        } => {
            if cfg.sks.is_some() {
                return Err(format!("legacy profile '{}' must not carry SKS schedule", profile.name));
            }
            if cfg.digest_bytes < digest_bytes || cfg.digest_bytes > 32 {
                return Err(format!(
                    "whir_digest_bytes {} violates profile '{}' minimum {}",
                    cfg.digest_bytes, profile.name, digest_bytes
                ));
            }
            if cfg.ood_samples < 2 {
                return Err("whir_ood_samples must be >= 2".into());
            }
            let n_r = cfg.fold_ks.len();
            let eff_target = target_bits + round_soundness_margin(n_r, regime);
            let mut cur_vars = cfg.num_vars;
            let mut prev_dom = u32::MAX;
            let max_dom = if cfg.num_vars >= 20 { 29 } else { 27 };
            for r in 0..n_r {
                let k = cfg.fold_ks[r];
                let inv_r = cfg.inv_rate_log2s[r];
                let q = cfg.queries[r] as u32;
                let pow = cfg.pow_bits[r];
                if k == 0 || k >= cur_vars {
                    return Err(format!("invalid fold_k={} at round {}", k, r));
                }
                if pow > 64 {
                    return Err(format!("invalid pow_bits={} > 64 at round {}", pow, r));
                }
                let dom = cur_vars + inv_r;
                if dom > max_dom || dom <= k {
                    return Err(format!("invalid domain_log2={} at round {}", dom, r));
                }
                if r > 0 && dom >= prev_dom {
                    return Err(format!("domain_log2 must strictly shrink at round {}", r));
                }
                let min_q = min_queries_exact(regime, model, inv_r, pow, eff_target);
                if q < min_q {
                    return Err(format!(
                        "round {} queries {} < Lean soundness minimum {} (profile='{}', r={}, pow={}, eff_target={})",
                        r, q, min_q, profile.name, inv_r, pow, eff_target
                    ));
                }
                prev_dom = dom;
                cur_vars -= k;
            }
            Ok(())
        }
    }
}

pub fn print_usage() {
    println!("bip32-pq-opt — Ultra-Compact Post-Quantum BIP-32 Wallet Rescue STARK");
    println!();
    println!("USAGE:");
    println!("  bip32-pq-opt bench [--strict] [--full-pow] [--emit-lean <path>]");
    println!("  bip32-pq-opt bench-lanes [--full-pow] [--max-n <64>]");
    println!("  bip32-pq-opt prove --seed <hex> [--lane bip86|bip44|bip49|bip84|batch-bip86|batch-bip44|batch-bip49|batch-bip84|leaf-scalar|hardened-xpriv|hardened-xpub]");
    println!("                     [--path \"m/86'/0'/0'/0/0\"] [--prefix \"m/86'/0'/0'\"] [--purpose 44|49|84|86]");
    println!("                     [--batch-n <N> | --batch-leaves \"0/0,1/0,...\"]");
    println!("                     [--profile nist64|pq100-strict|pq100|cl128|cap128] (default: nist64)");
    println!("                     [--sighash <64-hex> [--sighash-type <u32>] [--input-index <u32>]]");
    println!("                     [--allow-post-ecc-reduced] [--out-proof proof.bin] [--out-claim claim.json]");
    println!("  bip32-pq-opt vk-export [--lane <lane>] [--seed-len <16..64>] [--claim-version 1|2|3] [--purpose <p>] [--batch-n <N>] [--spend-v2] [--out-vk vk.bin]");
    println!("  bip32-pq-opt verify --proof <proof.bin> --claim <claim.json> [--vk <vk.bin>] [--allow-post-ecc-reduced] [--unhardened \"change/index,...\"]");
    println!();
    println!("SECURITY PROFILES (all FULL PoW + FULL SKS-FS + FULL HVZK in prove/verify):");
    println!("  nist64        100-bit Post-Quantum NIST MAXDEPTH=2^64 QROM (Mixed Fp5+Fp6, BCHKS25, SKS-FS K=1, 256b) [~51 KB, default]");
    println!("  pq100-strict  100-bit Post-Quantum Unbounded-Depth QROM (Mixed Fp6+Fp7, BCHKS25, SKS-FS K=16, 256b) [~64 KB]");
    println!("  pq100         100-bit Post-Quantum Query-Round QROM Johnson over Fp5 (256b SHA-256) [~68 KB]");
    println!("  cl128         128-bit Classical ROM Provable Johnson over Fp5 (256b SHA-256) [~48 KB]");
    println!("  cap128        128-bit Classical ROM Capacity over Fp5 (192b SHA-256) [~30 KB]");
}

fn has_flag(args: &[String], name: &str) -> bool {
    args.iter().any(|a| a == name)
}

fn vk_cache_path(
    seed_len: usize,
    claim_version: u32,
    lane: StatementLane,
    purpose: u32,
    batch_n: u32,
    has_spend_v2: bool,
) -> String {
    if lane == StatementLane::Bip86 && claim_version <= 2 {
        format!(".cache/vk_s{}_v{}.bin", seed_len, claim_version)
    } else {
        format!(
            ".cache/vk_{}_s{}_p{}_n{}_sp{}_v{}.bin",
            lane.cli_name(),
            seed_len,
            purpose,
            batch_n,
            u8::from(has_spend_v2),
            claim_version
        )
    }
}

pub fn run_vk_export_cmd(args: &[String], g_table: &WindowedGTable8) {
    let lane_str = flag_val(args, "--lane").unwrap_or_else(|| "bip86".to_string());
    let lane = StatementLane::from_cli_name(&lane_str).unwrap_or_else(|| {
        eprintln!("error: unknown --lane '{}'", lane_str);
        process::exit(2);
    });
    let seed_len: usize = flag_val(args, "--seed-len")
        .map(|s| parse_cli_usize(&s, "--seed-len"))
        .unwrap_or(64);
    if !(16..=64).contains(&seed_len) {
        eprintln!("error: --seed-len must be in 16..=64, got {}", seed_len);
        process::exit(2);
    }
    let default_cv = if lane == StatementLane::Bip86 { 2 } else { 3 };
    let claim_version: u32 = flag_val(args, "--claim-version")
        .map(|s| parse_cli_u32(&s, "--claim-version"))
        .unwrap_or(default_cv);
    if lane == StatementLane::Bip86 && claim_version != 1 && claim_version != 2 {
        eprintln!("error: --claim-version for bip86 must be 1 or 2, got {}", claim_version);
        process::exit(2);
    }
    if lane != StatementLane::Bip86 && claim_version != 3 {
        eprintln!("error: --claim-version for lane '{}' must be 3, got {}", lane.cli_name(), claim_version);
        process::exit(2);
    }
    let purpose: u32 = flag_val(args, "--purpose")
        .map(|s| parse_cli_u32(&s, "--purpose"))
        .unwrap_or_else(|| lane.default_purpose());
    if !matches!(purpose, 44 | 49 | 84 | 86) {
        eprintln!("error: --purpose must be 44, 49, 84, or 86");
        process::exit(2);
    }
    if !lane.is_reduced() && purpose != lane.default_purpose() {
        eprintln!(
            "error: lane '{}' requires purpose {}', got {}'",
            lane.cli_name(),
            lane.default_purpose(),
            purpose
        );
        process::exit(2);
    }
    let batch_n: u32 = flag_val(args, "--batch-n")
        .map(|s| parse_cli_u32(&s, "--batch-n"))
        .unwrap_or(1);
    if !lane.is_batch() && batch_n != 1 {
        eprintln!("error: --batch-n > 1 is only valid for batch-* lanes");
        process::exit(2);
    }
    if batch_n == 0 || batch_n > 256 {
        eprintln!("error: --batch-n must be in 1..=256");
        process::exit(2);
    }
    let out_vk = flag_val(args, "--out-vk").unwrap_or_else(|| {
        if lane == StatementLane::Bip86 {
            format!("vk_s{}_v{}.bin", seed_len, claim_version)
        } else {
            format!("vk_{}_s{}_p{}_n{}_v3.bin", lane.cli_name(), seed_len, purpose, batch_n)
        }
    });
    let has_spend_v2 = has_flag(args, "--spend-v2") || claim_version == 2;
    let t0 = Instant::now();
    let cs_pub = build_verifier_lane_circuit_structure(
        lane, seed_len, claim_version, purpose, batch_n, has_spend_v2, g_table,
    );
    let vk = VerifierKey::from_cs_with_lane(
        &cs_pub,
        seed_len,
        claim_version,
        lane as u32,
        purpose,
        batch_n,
    );
    let bytes = vk.as_bytes();
    fs::write(&out_vk, bytes).unwrap_or_else(|e| {
        eprintln!("error writing {}: {}", out_vk, e);
        process::exit(1);
    });
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!("=== bip32-pq-opt VK-EXPORT COMPLETE ===");
    println!(
        "  Circuit            : lane={} | purpose={}' | batch_n={} | seed_len={} B | claim_version=v{}",
        lane.cli_name(), purpose, batch_n, seed_len, claim_version
    );
    println!(
        "  Dimensions         : pub={} | priv={} | constraints={} | lookups={} | table_rows={}",
        vk.num_pub, vk.num_priv, vk.num_constraints, vk.num_lookups, vk.total_table_rows
    );
    println!("  VK File Size       : {} B ({:.2} MB)", bytes.len(), bytes.len() as f64 / (1024.0 * 1024.0));
    println!("  VK SHA-256         : {}", to_hex(&vk.vk_hash));
    println!("  Export Time        : {:.1} ms -> {}", elapsed_ms, out_vk);
}

fn flag_val(args: &[String], name: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == name).map(|w| w[1].clone())
}

fn print_reduced_lane_warning(lane: StatementLane) {
    eprintln!("!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!");
    eprintln!("WARNING: POST-ECC-DISABLED REDUCED LANE ('{}', flag 0x08)", lane.cli_name());
    match lane {
        StatementLane::ReducedLeafScalar => {
            eprintln!("  Reveals the untweaked leaf private scalar k5 in the public claim!");
            eprintln!("  ONLY safe AFTER Bitcoin disables ECC (ECDSA/Schnorr) spending on-chain.");
        }
        StatementLane::ReducedHardenedXpriv => {
            eprintln!("  Reveals the hardened account extended private key (k3, c3) in the public claim!");
            eprintln!("  Links ALL sibling addresses under this account and exposes account signing keys.");
            eprintln!("  ONLY safe AFTER ECC spending is disabled AND sibling-linking is acceptable.");
        }
        StatementLane::ReducedHardenedXpub => {
            eprintln!("  Reveals the hardened account extended public key (P3, c3) in the public claim!");
            eprintln!("  Links ALL sibling addresses under this account (and reveals public keys).");
            eprintln!("  ONLY safe AFTER ECC spending is disabled AND sibling-linking is acceptable.");
        }
        _ => {}
    }
    eprintln!("!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!");
}

pub fn run_prove_cmd(args: &[String], g_table: &WindowedGTable8, hw_mhps: f64) {
    let seed_hex = flag_val(args, "--seed").unwrap_or_else(|| {
        eprintln!("error: --seed <hex> is required (16 to 64 bytes hex)");
        process::exit(2);
    });
    let mut seed = parse_hex(&seed_hex).unwrap_or_else(|e| {
        eprintln!("error parsing --seed: {}", e);
        process::exit(2);
    });
    if seed.len() < 16 || seed.len() > 64 {
        eprintln!("error: BIP-32 seed length must be 16..=64 bytes, got {}", seed.len());
        process::exit(2);
    }

    let lane_str = flag_val(args, "--lane").unwrap_or_else(|| "bip86".to_string());
    let lane = StatementLane::from_cli_name(&lane_str).unwrap_or_else(|| {
        eprintln!("error: unknown --lane '{}'", lane_str);
        process::exit(2);
    });
    let allow_reduced = has_flag(args, "--allow-post-ecc-reduced");
    if lane.is_reduced() {
        if !allow_reduced {
            eprintln!(
                "error: lane '{}' is a POST-ECC-DISABLED reduced statement (reveals key material).",
                lane.cli_name()
            );
            eprintln!("       Re-run with --allow-post-ecc-reduced ONLY if ECC spending is disabled and you accept the security tradeoff.");
            process::exit(2);
        }
        print_reduced_lane_warning(lane);
    }

    let profile_name = flag_val(args, "--profile").unwrap_or_else(|| "nist64".to_string());
    let profile = parse_profile(&profile_name).unwrap_or_else(|e| {
        eprintln!("error: {}", e);
        process::exit(2);
    });
    let out_proof = flag_val(args, "--out-proof").unwrap_or_else(|| "proof.bin".to_string());
    let out_claim = flag_val(args, "--out-claim").unwrap_or_else(|| "claim.json".to_string());

    let spend_v2 = flag_val(args, "--sighash").map(|sh_hex| {
        let bytes = parse_hex(&sh_hex).unwrap_or_else(|e| {
            eprintln!("error parsing --sighash: {}", e);
            process::exit(2);
        });
        let digest: [u8; 32] = bytes.try_into().unwrap_or_else(|_| {
            eprintln!("error: --sighash must be exactly 32 bytes (64 hex chars)");
            process::exit(2);
        });
        let sighash_type = flag_val(args, "--sighash-type")
            .map(|s| parse_cli_u32(&s, "--sighash-type"))
            .unwrap_or(0);
        let input_index = flag_val(args, "--input-index")
            .map(|s| parse_cli_u32(&s, "--input-index"))
            .unwrap_or(0);
        SpendBindingV2 {
            sighash_digest: digest,
            sighash_type,
            input_index,
        }
    });

    let purpose_override: Option<u32> = flag_val(args, "--purpose")
        .map(|s| parse_cli_u32(&s, "--purpose"));

    let t_total = Instant::now();
    let (cs, journal, pub_inputs, purpose, batch_n) = match lane {
        StatementLane::Bip86 => {
            let path_str = flag_val(args, "--path").unwrap_or_else(|| "m/86'/0'/0'/0/0".to_string());
            let (path, purp) = parse_bip32_5hop_path(&path_str, Some(86)).unwrap_or_else(|e| {
                eprintln!("error parsing --path: {}", e);
                process::exit(2);
            });
            let (cs, j, p) = build_full_bip86_r1cs_with_binding(&seed, &path, spend_v2.as_ref(), g_table);
            (cs, j, p, purp, 1u32)
        }
        StatementLane::Bip44 | StatementLane::Bip49 | StatementLane::Bip84 => {
            let def_p = lane.default_purpose();
            let path_str = flag_val(args, "--path")
                .unwrap_or_else(|| format!("m/{}'/0'/0'/0/0", def_p));
            let (path, purp) = parse_bip32_5hop_path(&path_str, Some(def_p)).unwrap_or_else(|e| {
                eprintln!("error parsing --path: {}", e);
                process::exit(2);
            });
            let (cs, j, p) = build_legacy_bip32_r1cs(&seed, &path, lane, spend_v2.as_ref(), g_table);
            (cs, j, p, purp, 1u32)
        }
        StatementLane::BatchBip86
        | StatementLane::BatchBip44
        | StatementLane::BatchBip49
        | StatementLane::BatchBip84 => {
            let def_p = lane.default_purpose();
            let pref_str = flag_val(args, "--prefix")
                .or_else(|| flag_val(args, "--path"))
                .unwrap_or_else(|| format!("m/{}'/0'/0'", def_p));
            let (prefix3, purp) = parse_bip32_prefix3(&pref_str, Some(def_p)).unwrap_or_else(|e| {
                eprintln!("error parsing --prefix: {}", e);
                process::exit(2);
            });
            let leaves: Vec<(u32, u32)> = if let Some(ls) = flag_val(args, "--batch-leaves") {
                parse_batch_leaves(&ls).unwrap_or_else(|e| {
                    eprintln!("error parsing --batch-leaves: {}", e);
                    process::exit(2);
                })
            } else {
                let n: u32 = flag_val(args, "--batch-n")
                    .map(|s| parse_cli_u32(&s, "--batch-n"))
                    .unwrap_or(4);
                if n == 0 || n > 256 {
                    eprintln!("error: --batch-n must be in 1..=256");
                    process::exit(2);
                }
                (0..n).map(|i| (0, i)).collect()
            };
            if leaves.len() > 256 {
                eprintln!("error: --batch-leaves cannot exceed 256 outputs");
                process::exit(2);
            }
            let bn = leaves.len() as u32;
            let (cs, j, p, _root) = build_batch_bip32_r1cs(&seed, &prefix3, &leaves, lane, spend_v2.as_ref(), g_table);
            (cs, j, p, purp, bn)
        }
        StatementLane::ReducedLeafScalar => {
            let def_p = purpose_override.unwrap_or(86);
            let path_str = flag_val(args, "--path")
                .unwrap_or_else(|| format!("m/{}'/0'/0'/0/0", def_p));
            let (path, purp) = parse_bip32_5hop_path(&path_str, purpose_override).unwrap_or_else(|e| {
                eprintln!("error parsing --path: {}", e);
                process::exit(2);
            });
            let (cs, j, p) = build_reduced_leaf_scalar_r1cs(&seed, &path, purp, spend_v2.as_ref(), g_table);
            (cs, j, p, purp, 1u32)
        }
        StatementLane::ReducedHardenedXpriv | StatementLane::ReducedHardenedXpub => {
            let def_p = purpose_override.unwrap_or(86);
            let pref_str = flag_val(args, "--prefix")
                .or_else(|| flag_val(args, "--path"))
                .unwrap_or_else(|| format!("m/{}'/0'/0'", def_p));
            let (prefix3, purp) = parse_bip32_prefix3(&pref_str, purpose_override).unwrap_or_else(|e| {
                eprintln!("error parsing --prefix: {}", e);
                process::exit(2);
            });
            let out_xpub = lane == StatementLane::ReducedHardenedXpub;
            let (cs, j, p) = build_reduced_hardened_r1cs(&seed, &prefix3, purp, out_xpub, spend_v2.as_ref(), g_table);
            (cs, j, p, purp, 1u32)
        }
    };

    let seed_len = seed.len();
    zeroize_bytes(&mut seed);
    let deg_gkr = match profile.kind {
        ProfileKind::StrictZeroGap { ext_gkr, .. } => ext_gkr as usize,
        ProfileKind::Legacy { .. } => 5,
    };
    let log_w = zk_required_log_w_for_deg(&cs, deg_gkr);
    let logup_denom = ((cs.lookups.len() + cs.total_table_rows()) as u64).max(LOGUP_DENOM_BOUND);

    // FULL PoW & FULL SKS-FS ALWAYS in CLI prove mode!
    let cfg = match profile.kind {
        ProfileKind::StrictZeroGap { .. } => {
            let spec = strict_qrom_spec_for(profile.name, log_w, logup_denom);
            spec.to_whir_config(false)
        }
        ProfileKind::Legacy {
            regime,
            model,
            target_bits,
            digest_bytes,
        } => {
            let (cfg, _cand) = auto_whir_single_config(
                profile.name,
                log_w,
                regime,
                model,
                target_bits,
                digest_bytes,
                hw_mhps,
                4000.0,
                None,
            );
            cfg
        }
    };
    let (proof, st) = spartan_whir_prove(&cs, &journal, &cfg);

    // Self-check before writing artifacts
    spartan_whir_verify(&cs, &journal, &pub_inputs, &cfg, &proof)
        .expect("internal error: generated proof failed self-verification");

    let claim_version = u32::from_le_bytes(journal[0..4].try_into().unwrap());
    let claim_flags = u32::from_le_bytes(journal[4..8].try_into().unwrap());
    let vk = VerifierKey::from_cs_with_lane(
        &cs,
        seed_len,
        claim_version,
        lane as u32,
        purpose,
        batch_n,
    );
    let cache_vk = vk_cache_path(seed_len, claim_version, lane, purpose, batch_n, spend_v2.is_some());
    if !std::path::Path::new(&cache_vk).exists() {
        let _ = fs::create_dir_all(".cache");
        let _ = fs::write(&cache_vk, vk.as_bytes());
    }
    let claim_json = render_claim_json(
        profile,
        lane,
        purpose,
        batch_n,
        claim_version,
        claim_flags,
        seed_len,
        &vk.vk_hash,
        &journal,
        spend_v2.as_ref(),
        proof.len(),
        logup_denom,
        &cfg,
    );

    fs::write(&out_proof, &proof).unwrap_or_else(|e| {
        eprintln!("error writing {}: {}", out_proof, e);
        process::exit(1);
    });
    fs::write(&out_claim, &claim_json).unwrap_or_else(|e| {
        eprintln!("error writing {}: {}", out_claim, e);
        process::exit(1);
    });

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    println!("=== bip32-pq-opt PROVE COMPLETE (FULL PoW / FULL SKS-FS) ===");
    println!("  Lane               : {} (purpose={}', batch_n={}, log_w={})", lane.cli_name(), purpose, batch_n, log_w);
    println!("  Profile            : {} ({})", profile.name, profile.description);
    println!("  Claim Version      : v{} ({} B journal, flags=0x{:x})", claim_version, journal.len(), claim_flags);
    if claim_version <= 2 {
        println!("  Taproot Output Key : {}", to_hex(&journal[8..40]));
        println!("  Path Commitment    : {}", to_hex(&journal[40..72]));
    } else {
        let out_len = (batch_n as usize) * lane.output_item_bytes();
        let out_root = claim_v3_outputs_merkle_root(lane, batch_n, &journal[52..52 + out_len]).unwrap();
        println!("  Path Commitment    : {}", to_hex(&journal[20..52]));
        println!("  Outputs Root       : {} ({} outputs, {} B)", to_hex(&out_root), batch_n, out_len);
    }
    if let Some(ref v2) = spend_v2 {
        println!(
            "  BIP-341 Sighash    : {} (type={}, input={})",
            to_hex(&v2.sighash_digest),
            v2.sighash_type,
            v2.input_index
        );
    }
    println!(
        "  Proof Size         : {} B ({:.2} KB{} -> {:.2}x smaller than roasbeef Succinct 222,668 B)",
        proof.len(),
        proof.len() as f64 / 1024.0,
        if batch_n > 1 { format!(", {:.1} B/UTXO", proof.len() as f64 / batch_n as f64) } else { String::new() },
        SOTA_SUCCINCT_SEAL_BYTES / (proof.len() as f64)
    );
    println!("  Proving Time       : {:.1} ms (total incl. circuit build: {:.1} ms)", st.prove_ms, total_ms);
    println!("  Artifacts Written  : {} & {}", out_proof, out_claim);
}

pub fn run_verify_cmd(args: &[String]) {
    let proof_path = flag_val(args, "--proof").unwrap_or_else(|| {
        eprintln!("error: --proof <proof.bin> is required");
        process::exit(2);
    });
    let claim_path = flag_val(args, "--claim").unwrap_or_else(|| {
        eprintln!("error: --claim <claim.json> is required");
        process::exit(2);
    });
    let explicit_vk_path = flag_val(args, "--vk");
    let allow_reduced = has_flag(args, "--allow-post-ecc-reduced");
    let unhardened_opt = flag_val(args, "--unhardened");

    let proof = fs::read(&proof_path).unwrap_or_else(|e| {
        eprintln!("error reading {}: {}", proof_path, e);
        process::exit(1);
    });
    let claim_str = fs::read_to_string(&claim_path).unwrap_or_else(|e| {
        eprintln!("error reading {}: {}", claim_path, e);
        process::exit(1);
    });

    let res: Result<(String, StatementLane, u32, u32, u32, String, String, f64, f64, String), String> = (|| {
        let obj = parse_flat_json_object(&claim_str)?;
        let profile_str = json_req_str(&obj, "security_profile")?;
        let profile = parse_profile(&profile_str)?;
        let claim_version = json_req_u32(&obj, "claim_version")?;
        let claim_flags = json_req_u32(&obj, "claim_flags")?;
        let seed_len = json_req_u32(&obj, "seed_len_bytes")? as usize;
        if !(16..=64).contains(&seed_len) {
            return Err(format!("invalid seed_len_bytes {}", seed_len));
        }
        let path_commit = json_req_str(&obj, "path_commitment")?;
        let journal_hex = json_req_str(&obj, "journal_hex")?;
        let journal = parse_hex(&journal_hex)?;

        // Parse & cross-check Claim v1 / v2 / v3 header and enforce reduced-lane safety gate!
        let (lane, purpose, batch_n, core_len, has_spend_v2, summary_key) = if claim_version == 1 || claim_version == 2 {
            let expected_flags = if claim_version == 1 { 1u32 } else { 3u32 };
            if claim_flags != expected_flags {
                return Err(format!("Claim v{} flags {} != expected {}", claim_version, claim_flags, expected_flags));
            }
            if let Some(req86) = json_opt_bool(&obj, "require_bip86")? {
                if !req86 {
                    return Err("claim.json: require_bip86 must be true for Claim v1/v2".into());
                }
            }
            let taproot_key = json_req_str(&obj, "taproot_output_key")?;
            let expected_jlen = if claim_version == 1 { 72usize } else { 112usize };
            if journal.len() != expected_jlen {
                return Err(format!("journal len {} != expected {} for v{}", journal.len(), expected_jlen, claim_version));
            }
            if u32::from_le_bytes(journal[0..4].try_into().unwrap()) != claim_version {
                return Err("journal version mismatch".into());
            }
            if u32::from_le_bytes(journal[4..8].try_into().unwrap()) != claim_flags {
                return Err("journal flags mismatch".into());
            }
            if to_hex(&journal[8..40]) != taproot_key.to_lowercase() {
                return Err("journal taproot_output_key mismatch".into());
            }
            if to_hex(&journal[40..72]) != path_commit.to_lowercase() {
                return Err("journal path_commitment mismatch".into());
            }
            if claim_version == 2 {
                let sh = json_req_str(&obj, "sighash_digest")?;
                let sht = json_req_u32(&obj, "sighash_type")?;
                let inp = json_req_u32(&obj, "input_index")?;
                if to_hex(&journal[72..104]) != sh.to_lowercase()
                    || u32::from_le_bytes(journal[104..108].try_into().unwrap()) != sht
                    || u32::from_le_bytes(journal[108..112].try_into().unwrap()) != inp
                {
                    return Err("journal Claim v2 spend binding mismatch".into());
                }
            }
            (StatementLane::Bip86, 86u32, 1u32, 72usize, claim_version == 2, taproot_key)
        } else if claim_version == 3 {
            if (claim_flags & !0x0F) != 0 {
                return Err(format!("Claim v3 unknown flag bits in 0x{:x}", claim_flags));
            }
            let lane_id = json_req_u32(&obj, "lane_id")?;
            let lane = StatementLane::from_id(lane_id)
                .ok_or_else(|| format!("unknown Claim v3 lane_id {}", lane_id))?;
            if lane == StatementLane::Bip86 {
                return Err("Claim v3 must not use lane_id 0 (use Claim v1/v2 for bip86)".into());
            }
            if let Some(lane_str) = json_opt_str(&obj, "lane")? {
                if lane_str != lane.cli_name() {
                    return Err(format!("Claim v3 lane '{}' != lane_id {} ('{}')", lane_str, lane_id, lane.cli_name()));
                }
            }
            if let Some(red_b) = json_opt_bool(&obj, "post_ecc_disabled_reduced")? {
                if red_b != lane.is_reduced() {
                    return Err("Claim v3 post_ecc_disabled_reduced mismatch with lane".into());
                }
            }
            let purpose = json_req_u32(&obj, "purpose")?;
            if !matches!(purpose, 44 | 49 | 84 | 86) {
                return Err(format!("Claim v3 invalid purpose {} (expected 44, 49, 84, or 86)", purpose));
            }
            if !lane.is_reduced() && purpose != lane.default_purpose() {
                return Err(format!(
                    "Claim v3 purpose {} mismatches fixed-purpose lane '{}' (expected {})",
                    purpose, lane.cli_name(), lane.default_purpose()
                ));
            }
            let batch_n = json_req_u32(&obj, "batch_n")?;
            if batch_n == 0 || batch_n > 256 {
                return Err(format!("Claim v3 batch_n {} out of range 1..=256", batch_n));
            }
            if !lane.is_batch() && batch_n != 1 {
                return Err(format!("Claim v3 non-batch lane '{}' requires batch_n == 1, got {}", lane.cli_name(), batch_n));
            }
            let is_reduced_flag = (claim_flags & CLAIM_V3_FLAG_POST_ECC_REDUCED) != 0;
            let is_full_zk_flag = (claim_flags & CLAIM_V3_FLAG_FULL_ZK) != 0;
            if is_reduced_flag != lane.is_reduced() || is_reduced_flag == is_full_zk_flag {
                return Err("Claim v3 flags inconsistent with lane reduced/full-ZK classification".into());
            }
            if is_reduced_flag {
                if !allow_reduced {
                    return Err(format!(
                        "REFUSED: proof uses POST-ECC-DISABLED reduced lane '{}' (flag 0x08). Pass --allow-post-ecc-reduced ONLY if ECC spending is disabled!",
                        lane.cli_name()
                    ));
                }
                print_reduced_lane_warning(lane);
            }
            let is_batch_flag = (claim_flags & CLAIM_V3_FLAG_BATCH) != 0;
            if is_batch_flag != (batch_n > 1) {
                return Err("Claim v3 batch flag mismatch".into());
            }
            let has_v2 = (claim_flags & CLAIM_V3_FLAG_SPEND_V2) != 0;
            let out_len = (batch_n as usize) * lane.output_item_bytes();
            let core_len = 52 + out_len;
            let expected_jlen = core_len + if has_v2 { 40 } else { 0 };
            if journal.len() != expected_jlen {
                return Err(format!("Claim v3 journal len {} != expected {}", journal.len(), expected_jlen));
            }
            if u32::from_le_bytes(journal[0..4].try_into().unwrap()) != 3
                || u32::from_le_bytes(journal[4..8].try_into().unwrap()) != claim_flags
                || u32::from_le_bytes(journal[8..12].try_into().unwrap()) != lane_id
                || u32::from_le_bytes(journal[12..16].try_into().unwrap()) != purpose
                || u32::from_le_bytes(journal[16..20].try_into().unwrap()) != batch_n
            {
                return Err("Claim v3 journal header mismatch".into());
            }
            if to_hex(&journal[20..52]) != path_commit.to_lowercase() {
                return Err("Claim v3 path_commitment mismatch".into());
            }
            let payload = &journal[52..52 + out_len];
            let payload_hex = to_hex(payload);
            if let Some(claim_pay) = json_opt_str(&obj, "outputs_payload_hex")? {
                if claim_pay.to_lowercase() != payload_hex {
                    return Err("Claim v3 outputs_payload_hex mismatch".into());
                }
            }
            let out_root = claim_v3_outputs_merkle_root(lane, batch_n, payload)?;
            let out_root_hex = to_hex(&out_root);
            if let Some(claim_root) = json_opt_str(&obj, "outputs_merkle_root")? {
                if claim_root.to_lowercase() != out_root_hex {
                    return Err("Claim v3 outputs_merkle_root mismatch".into());
                }
            }
            if has_v2 {
                let sh = json_req_str(&obj, "sighash_digest")?;
                let sht = json_req_u32(&obj, "sighash_type")?;
                let inp = json_req_u32(&obj, "input_index")?;
                if to_hex(&journal[core_len..core_len + 32]) != sh.to_lowercase()
                    || u32::from_le_bytes(journal[core_len + 32..core_len + 36].try_into().unwrap()) != sht
                    || u32::from_le_bytes(journal[core_len + 36..core_len + 40].try_into().unwrap()) != inp
                {
                    return Err("Claim v3 spend_v2 tail mismatch".into());
                }
            }
            // Plaintext cryptographic post-checks & full convenience-field integrity checks!
            let summary = match lane {
                StatementLane::Bip44 | StatementLane::Bip49 | StatementLane::Bip84 => {
                    let pk33: [u8; 33] = payload.try_into().map_err(|_| "invalid legacy pubkey length")?;
                    let (h160, spk) = derive_legacy_script_from_pubkey33(purpose, &pk33);
                    if let Some(cpk) = json_opt_str(&obj, "compressed_pubkey_hex")? {
                        if cpk.to_lowercase() != to_hex(&pk33) {
                            return Err("Claim v3 legacy compressed_pubkey_hex mismatch".into());
                        }
                    }
                    if let Some(ch) = json_opt_str(&obj, "hash160_hex")? {
                        if ch.to_lowercase() != to_hex(&h160) {
                            return Err("Claim v3 legacy hash160_hex mismatch".into());
                        }
                    }
                    if let Some(cs) = json_opt_str(&obj, "script_pubkey_hex")? {
                        if cs.to_lowercase() != to_hex(&spk) {
                            return Err("Claim v3 legacy script_pubkey_hex mismatch".into());
                        }
                    }
                    format!("P5={} | Hash160={} | spk={}", to_hex(&pk33), to_hex(&h160), to_hex(&spk))
                }
                StatementLane::ReducedLeafScalar => {
                    let k5: [u8; 32] = payload.try_into().map_err(|_| "invalid leaf scalar length")?;
                    let (p5, qx, spk_opt) = derive_plaintext_from_leaf_scalar(&k5, purpose)?;
                    if let Some(ks) = json_opt_str(&obj, "leaf_scalar_hex")? {
                        if ks.to_lowercase() != to_hex(&k5) {
                            return Err("Claim v3 leaf_scalar_hex mismatch".into());
                        }
                    }
                    if let Some(dp) = json_opt_str(&obj, "derived_pubkey_hex")? {
                        if dp.to_lowercase() != to_hex(&p5) {
                            return Err("Claim v3 derived_pubkey_hex mismatch".into());
                        }
                    }
                    if let Some(dq) = json_opt_str(&obj, "derived_taproot_output_key")? {
                        if dq.to_lowercase() != to_hex(&qx) {
                            return Err("Claim v3 derived_taproot_output_key mismatch".into());
                        }
                    }
                    if let Some(ds) = json_opt_str(&obj, "derived_script_pubkey_hex")? {
                        let exp_spk = spk_opt
                            .as_ref()
                            .ok_or("Claim v3 derived_script_pubkey_hex unexpected for purpose 86")?;
                        if ds.to_lowercase() != to_hex(exp_spk) {
                            return Err("Claim v3 derived_script_pubkey_hex mismatch".into());
                        }
                    }
                    format!("k5->P5={} | TaprootQ.x={}", to_hex(&p5), to_hex(&qx))
                }
                StatementLane::ReducedHardenedXpriv | StatementLane::ReducedHardenedXpub => {
                    if lane == StatementLane::ReducedHardenedXpriv {
                        if let Some(ak) = json_opt_str(&obj, "account_xpriv_key_hex")? {
                            if ak.to_lowercase() != to_hex(&payload[0..32]) {
                                return Err("Claim v3 account_xpriv_key_hex mismatch".into());
                            }
                        }
                        if let Some(ac) = json_opt_str(&obj, "account_chain_code_hex")? {
                            if ac.to_lowercase() != to_hex(&payload[32..64]) {
                                return Err("Claim v3 account_chain_code_hex mismatch".into());
                            }
                        }
                    } else {
                        if let Some(ap) = json_opt_str(&obj, "account_xpub_key_hex")? {
                            if ap.to_lowercase() != to_hex(&payload[0..33]) {
                                return Err("Claim v3 account_xpub_key_hex mismatch".into());
                            }
                        }
                        if let Some(ac) = json_opt_str(&obj, "account_chain_code_hex")? {
                            if ac.to_lowercase() != to_hex(&payload[33..65]) {
                                return Err("Claim v3 account_chain_code_hex mismatch".into());
                            }
                        }
                    }
                    if let Some(ref uh) = unhardened_opt {
                        let leaves = parse_batch_leaves(uh)?;
                        let mut parts = Vec::with_capacity(leaves.len());
                        for (ch, idx) in leaves {
                            let (p5, qx) = derive_plaintext_from_hardened(lane, payload, ch, idx)?;
                            if matches!(purpose, 44 | 49 | 84) {
                                let (h160, spk) = derive_legacy_script_from_pubkey33(purpose, &p5);
                                parts.push(format!(
                                    "({}/{}) P5={} Hash160={} spk={}",
                                    ch, idx, to_hex(&p5), to_hex(&h160), to_hex(&spk)
                                ));
                            } else {
                                parts.push(format!(
                                    "({}/{}) P5={} Q.x={}",
                                    ch, idx, to_hex(&p5), to_hex(&qx)
                                ));
                            }
                        }
                        format!("acct->[{}]", parts.join("; "))
                    } else {
                        format!("outputs_root={}", out_root_hex)
                    }
                }
                _ => format!("outputs_root={} (N={})", out_root_hex, batch_n),
            };
            (lane, purpose, batch_n, core_len, has_v2, summary)
        } else {
            return Err(format!("unsupported claim_version {}", claim_version));
        };

        let num_vars = json_req_u32(&obj, "whir_num_vars")?;
        let digest_bytes = json_req_u32(&obj, "whir_digest_bytes")? as usize;
        let ood_samples = json_req_u32(&obj, "whir_ood_samples")? as usize;
        let fold_ks = json_req_u32_vec(&obj, "whir_fold_ks")?;
        let inv_rate_log2s = json_req_u32_vec(&obj, "whir_inv_rate_log2s")?;
        let queries: Vec<usize> = json_req_u32_vec(&obj, "whir_queries")?
            .into_iter()
            .map(|x| x as usize)
            .collect();
        let pow_bits = json_req_u32_vec(&obj, "whir_pow_bits")?;
        let has_sks_key = obj.contains_key("whir_sks_ext_gkr");
        let logup_denom = if has_sks_key || obj.contains_key("whir_sks_logup_denom") {
            json_req_u64(&obj, "whir_sks_logup_denom")?
        } else {
            LOGUP_DENOM_BOUND
        };
        let sks = if has_sks_key {
            let ext_gkr_deg = json_req_u32(&obj, "whir_sks_ext_gkr")?;
            let ext_pcs_deg = json_req_u32(&obj, "whir_sks_ext_pcs")?;
            let sc9_t = json_req_u64(&obj, "whir_sks_sc9_t")?;
            let sc5_t = json_req_u64(&obj, "whir_sks_sc5_t")?;
            let sc3_t = json_req_u64(&obj, "whir_sks_sc3_t")?;
            let sc2_gkr_t = json_req_u64(&obj, "whir_sks_sc2_gkr_t")?;
            let sc2_pcs_t = json_req_u64(&obj, "whir_sks_sc2_pcs_t")?;
            let logup_t = json_req_u64(&obj, "whir_sks_logup_t")?;
            let batch_t = json_req_u64(&obj, "whir_sks_batch_t")?;
            let dom_base_log2s = json_req_u32_vec(&obj, "whir_sks_dom_base_log2s")?;
            let coset_counts: Vec<usize> = json_req_u32_vec(&obj, "whir_sks_coset_counts")?
                .into_iter()
                .map(|x| x as usize)
                .collect();
            let bchks_ms = json_req_u32_vec(&obj, "whir_sks_bchks_ms")?;
            let flat_fold_ts = json_req_u64_vec(&obj, "whir_sks_fold_ts")?;
            let expected_fold_len: usize = fold_ks.iter().map(|&k| k as usize).sum();
            if flat_fold_ts.len() != expected_fold_len {
                return Err("claim.json: whir_sks_fold_ts length != sum(whir_fold_ks)".into());
            }
            let mut fold_ts = Vec::with_capacity(fold_ks.len());
            let mut off = 0usize;
            for &k in &fold_ks {
                let ku = k as usize;
                fold_ts.push(flat_fold_ts[off..off + ku].to_vec());
                off += ku;
            }
            let shift_ts = json_req_u64_vec(&obj, "whir_sks_shift_ts")?;
            let query_t_effs = json_req_u64_vec(&obj, "whir_sks_query_t_effs")?;
            let k_branches = json_req_u32_vec(&obj, "whir_sks_k_branches")?;
            let query_p_pows = json_req_u64_vec(&obj, "whir_sks_query_p_pows")?;
            Some(StrictSksSchedule {
                ext_gkr_deg,
                ext_pcs_deg,
                sc9_t,
                sc5_t,
                sc3_t,
                sc2_gkr_t,
                sc2_pcs_t,
                logup_t,
                batch_t,
                dom_base_log2s,
                coset_counts,
                bchks_ms,
                fold_ts,
                shift_ts,
                query_t_effs,
                k_branches,
                query_p_pows,
            })
        } else {
            None
        };

        let cfg = WhirConfig {
            name: profile.name,
            num_vars,
            digest_bytes,
            ood_samples,
            fold_ks,
            inv_rate_log2s,
            queries,
            pow_bits,
            sks,
        };

        let t_setup = Instant::now();
        let claim_vk_hex_opt = json_opt_str(&obj, "vk_sha256")?;
        let (vk, vk_source) = if let Some(ref vk_p) = explicit_vk_path {
            let vk = VerifierKey::from_file(vk_p)?;
            (vk, format!("compact CSR vk.bin ({})", vk_p))
        } else {
            let cache_p = vk_cache_path(seed_len, claim_version, lane, purpose, batch_n, has_spend_v2);
            let cached_ok = VerifierKey::from_file(&cache_p).ok().filter(|vk| {
                vk.seed_len == seed_len as u32
                    && vk.claim_version == claim_version
                    && vk.lane_id == lane as u32
                    && vk.purpose == purpose
                    && vk.batch_n == batch_n
                    && claim_vk_hex_opt
                        .as_ref()
                        .map(|h| h.to_lowercase() == to_hex(&vk.vk_hash))
                        .unwrap_or(true)
            });
            if let Some(vk) = cached_ok {
                (vk, format!("cached CSR {}", cache_p))
            } else {
                let (g_table, _) = WindowedGTable8::load_or_build(".cache/g_table8.bin");
                let cs_pub = build_verifier_lane_circuit_structure(
                    lane, seed_len, claim_version, purpose, batch_n, has_spend_v2, &g_table,
                );
                let vk = VerifierKey::from_cs_with_lane(&cs_pub, seed_len, claim_version, lane as u32, purpose, batch_n);
                let _ = fs::create_dir_all(".cache");
                let _ = fs::write(&cache_p, vk.as_bytes());
                (vk, "built+cached CSR vk".to_string())
            }
        };
        let setup_ms = t_setup.elapsed().as_secs_f64() * 1000.0;

        if vk.seed_len != seed_len as u32
            || vk.claim_version != claim_version
            || vk.lane_id != lane as u32
            || vk.purpose != purpose
            || vk.batch_n != batch_n
        {
            return Err(format!(
                "vk.bin circuit mismatch: vk has (lane={}, p={}, N={}, s={}, v{}), claim has (lane={}, p={}, N={}, s={}, v{})",
                vk.lane_id, vk.purpose, vk.batch_n, vk.seed_len, vk.claim_version,
                lane as u32, purpose, batch_n, seed_len, claim_version
            ));
        }
        if let Some(claim_vk_hex) = claim_vk_hex_opt {
            let actual_vk_hex = to_hex(&vk.vk_hash);
            if claim_vk_hex.to_lowercase() != actual_vk_hex {
                return Err(format!(
                    "vk_sha256 mismatch: claim specifies {}, verifier key has {}",
                    claim_vk_hex, actual_vk_hex
                ));
            }
        }

        let expected_log_w = zk_required_log_w_for_vk(&vk, cfg.ext_gkr_deg() as usize);
        let circuit_min_logup = (vk.num_lookups + vk.total_table_rows) as u64;

        validate_whir_cfg_soundness(profile, &cfg, expected_log_w, logup_denom, circuit_min_logup)?;

        let pub_inputs: Vec<Fp> = journal[0..core_len].iter().map(|&b| Fp::new(b as u32)).collect();
        let t_verify = Instant::now();
        spartan_whir_verify_vk(&vk, &journal, &pub_inputs, &cfg, &proof)
            .map_err(|e| format!("cryptographic proof verification failed: {}", e))?;
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;

        Ok((
            profile.name.to_string(),
            lane,
            purpose,
            batch_n,
            claim_version,
            summary_key,
            path_commit,
            verify_ms,
            setup_ms,
            vk_source,
        ))
    })();

    match res {
        Ok((prof, lane, purp, bn, ver, key, comm, verify_ms, setup_ms, vk_src)) => {
            println!("=== bip32-pq-opt VERIFY PASS ===");
            println!("  Lane               : {} (purpose={}', batch_n={})", lane.cli_name(), purp, bn);
            println!("  Profile            : {} (Lean 4 WHIR soundness bounds checked)", prof);
            println!("  Claim Version      : v{}", ver);
            println!("  Claim Output       : {}", key);
            println!("  Path Commitment    : {}", comm);
            println!("  Proof Size         : {} B ({:.2} KB)", proof.len(), proof.len() as f64 / 1024.0);
            println!(
                "  Verification Time  : {:.2} ms (VK load: {:.2} ms via {})",
                verify_ms, setup_ms, vk_src
            );
        }
        Err(msg) => {
            eprintln!("VERIFY FAIL: {}", msg);
            process::exit(1);
        }
    }
}

/// Comprehensive end-to-end benchmark across ALL new lanes:
/// - #1 Legacy Reused-Address Lanes (`bip44`, `bip49`, `bip84`) vs `bip86`
/// - #2 Multi-UTXO Same-Seed Batching (`batch-bip86`, `batch-bip84`) for `N = 1, 4, 16, 32, 64`
/// - #3 Post-ECC-Disabled Reduced Lanes (`leaf-scalar`, `hardened-xpriv`, `hardened-xpub`)
/// Proves AND verifies every single configuration!
pub fn run_bench_lanes_cmd(args: &[String], g_table: &WindowedGTable8, hw_mhps: f64) {
    let full_pow = has_flag(args, "--full-pow");
    let max_n: u32 = flag_val(args, "--max-n")
        .map(|s| s.parse::<u32>().expect("invalid --max-n"))
        .unwrap_or(64);
    let seed = parse_hex("000102030405060708090a0b0c0d0e0f").unwrap();
    let fast_mode = !full_pow;
    let pow_cap = if full_pow { None } else { Some(14) };

    println!(
        "=== bip32-pq-opt MULTI-LANE & MULTI-UTXO BENCHMARK ({}) ===",
        if full_pow { "FULL PoW + FULL SKS-FS" } else { "fast-loop capped PoW/SKS" }
    );

    let bench_one = |label: &str, cs: &crate::r1cs::ConstraintSystem, journal: &[u8], pub_fp: &[Fp], batch_n: u32| {
        let logup_d = ((cs.lookups.len() + cs.total_table_rows()) as u64).max(LOGUP_DENOM_BOUND);
        let log_w5 = zk_required_log_w_for_deg(cs, 5);
        let log_w6 = zk_required_log_w_for_deg(cs, 6);

        let cfg_n64 = strict_qrom_spec_for("nist64", log_w5, logup_d).to_whir_config(fast_mode);
        let (p_n64, st_n64) = spartan_whir_prove(cs, journal, &cfg_n64);
        let tv_n64 = Instant::now();
        spartan_whir_verify(cs, journal, pub_fp, &cfg_n64, &p_n64).expect("nist64 verify failed");
        let vms_n64 = tv_n64.elapsed().as_secs_f64() * 1000.0;

        let cfg_pq = strict_qrom_spec_for("pq100-strict", log_w6, logup_d).to_whir_config(fast_mode);
        let (p_pq, st_pq) = spartan_whir_prove(cs, journal, &cfg_pq);
        let tv_pq = Instant::now();
        spartan_whir_verify(cs, journal, pub_fp, &cfg_pq, &p_pq).expect("pq100-strict verify failed");
        let vms_pq = tv_pq.elapsed().as_secs_f64() * 1000.0;

        let (cfg_cl, _) = auto_whir_single_config(
            "cl128", log_w5, Regime::JohnsonBound, SecurityModel::ClassicalROM, 128, 32, hw_mhps, 4000.0, pow_cap,
        );
        let (p_cl, st_cl) = spartan_whir_prove(cs, journal, &cfg_cl);
        let tv_cl = Instant::now();
        spartan_whir_verify(cs, journal, pub_fp, &cfg_cl, &p_cl).expect("cl128 verify failed");
        let vms_cl = tv_cl.elapsed().as_secs_f64() * 1000.0;

        println!(
            "  {:<22} | log_w={}/{} | priv={:>7} L+T={:>7} | nist64: {:>6} B ({:>7.1} B/u, {:>6.0}ms/{:>5.1}ms) | pq100-strict: {:>6} B ({:>7.1} B/u, {:>6.0}ms/{:>5.1}ms) | cl128: {:>6} B ({:>6.0}ms/{:>5.1}ms)",
            label,
            log_w5,
            log_w6,
            cs.z.len() - 1 - cs.num_pub,
            cs.lookups.len() + cs.total_table_rows(),
            p_n64.len(),
            p_n64.len() as f64 / batch_n as f64,
            st_n64.prove_ms,
            vms_n64,
            p_pq.len(),
            p_pq.len() as f64 / batch_n as f64,
            st_pq.prove_ms,
            vms_pq,
            p_cl.len(),
            st_cl.prove_ms,
            vms_cl,
        );
    };

    println!("\n--- [1] Full-ZK Single-UTXO Lanes (BIP-86 Taproot vs Legacy BIP-44 / BIP-49 / BIP-84) ---");
    {
        let (cs, j, p) = build_full_bip86_r1cs_with_binding(&seed, &[86 | HARDENED, HARDENED, HARDENED, 0, 0], None, g_table);
        bench_one("bip86 (Taproot)", &cs, &j, &p, 1);
    }
    for (name, lane, purp) in [
        ("bip44 (P2PKH)", StatementLane::Bip44, 44u32),
        ("bip49 (P2SH-P2WPKH)", StatementLane::Bip49, 49u32),
        ("bip84 (P2WPKH)", StatementLane::Bip84, 84u32),
    ] {
        let (cs, j, p) = build_legacy_bip32_r1cs(&seed, &[purp | HARDENED, HARDENED, HARDENED, 0, 0], lane, None, g_table);
        bench_one(name, &cs, &j, &p, 1);
    }

    println!("\n--- [2] Full-ZK Native Multi-UTXO Same-Seed Batching (No Recursion, Mixed change={{0,1}}) ---");
    for &(lane_tag, lane, purp) in &[
        ("batch-bip86", StatementLane::BatchBip86, 86u32),
        ("batch-bip84", StatementLane::BatchBip84, 84u32),
    ] {
        for &n in &[1u32, 4, 16, 32, 64] {
            if n > max_n {
                continue;
            }
            let leaves: Vec<(u32, u32)> = (0..n).map(|i| (i & 1, i / 2)).collect();
            let prefix3 = [purp | HARDENED, HARDENED, HARDENED];
            let (cs, j, p, _) = build_batch_bip32_r1cs(&seed, &prefix3, &leaves, lane, None, g_table);
            bench_one(&format!("{} N={}", lane_tag, n), &cs, &j, &p, n);
        }
    }

    println!("\n--- [3] Post-ECC-Disabled Reduced Lanes (Opt-In Flag 0x08, Benchmark Only!) ---");
    {
        let (cs, j, p) = build_reduced_leaf_scalar_r1cs(&seed, &[86 | HARDENED, HARDENED, HARDENED, 0, 0], 86, None, g_table);
        bench_one("reduced leaf-scalar", &cs, &j, &p, 1);
    }
    {
        let (cs, j, p) = build_reduced_hardened_r1cs(&seed, &[86 | HARDENED, HARDENED, HARDENED], 86, false, None, g_table);
        bench_one("reduced hardened-xpriv", &cs, &j, &p, 1);
    }
    {
        let (cs, j, p) = build_reduced_hardened_r1cs(&seed, &[86 | HARDENED, HARDENED, HARDENED], 86, true, None, g_table);
        bench_one("reduced hardened-xpub", &cs, &j, &p, 1);
    }
}

/// Interactive line-based evaluator matching `Bip32PqLean/RefinementOracle.lean` for
/// 3-way Lean 4 <-> Rust <-> Python differential verification.
pub fn run_oracle_eval_cmd() {
    use std::io::{self, BufRead, Write};
    let stdin = io::stdin();
    let mut stdout = io::BufWriter::new(io::stdout());
    for line_res in stdin.lock().lines() {
        let Ok(line) = line_res else { break };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed == "quit" {
            break;
        }
        let toks: Vec<&str> = trimmed.split_whitespace().collect();
        let reply = match toks.as_slice() {
            ["barrett_mul", sa, sb] => {
                let a = Fp::new(sa.parse::<u32>().unwrap());
                let b = Fp::new(sb.parse::<u32>().unwrap());
                format!("{}", (a * b).0)
            }
            ["fp5_mul", a0, a1, a2, a3, a4, b0, b1, b2, b3, b4] => {
                let p = |s: &str| Fp::new(s.parse::<u32>().unwrap());
                let r = Fp5([p(a0), p(a1), p(a2), p(a3), p(a4)]) * Fp5([p(b0), p(b1), p(b2), p(b3), p(b4)]);
                format!("{} {} {} {} {}", r.0[0].0, r.0[1].0, r.0[2].0, r.0[3].0, r.0[4].0)
            }
            ["fp6_mul", a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5] => {
                let p = |s: &str| Fp::new(s.parse::<u32>().unwrap());
                let r = Fp6([p(a0), p(a1), p(a2), p(a3), p(a4), p(a5)])
                    * Fp6([p(b0), p(b1), p(b2), p(b3), p(b4), p(b5)]);
                format!("{} {} {} {} {} {}", r.0[0].0, r.0[1].0, r.0[2].0, r.0[3].0, r.0[4].0, r.0[5].0)
            }
            ["fp6_frob", a0, a1, a2, a3, a4, a5] => {
                let p = |s: &str| Fp::new(s.parse::<u32>().unwrap());
                let r = Fp6([p(a0), p(a1), p(a2), p(a3), p(a4), p(a5)]).frob();
                format!("{} {} {} {} {} {}", r.0[0].0, r.0[1].0, r.0[2].0, r.0[3].0, r.0[4].0, r.0[5].0)
            }
            ["fp7_mul", a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6] => {
                let p = |s: &str| Fp::new(s.parse::<u32>().unwrap());
                let r = Fp7([p(a0), p(a1), p(a2), p(a3), p(a4), p(a5), p(a6)])
                    * Fp7([p(b0), p(b1), p(b2), p(b3), p(b4), p(b5), p(b6)]);
                format!(
                    "{} {} {} {} {} {} {}",
                    r.0[0].0, r.0[1].0, r.0[2].0, r.0[3].0, r.0[4].0, r.0[5].0, r.0[6].0
                )
            }
            ["fp7_frob", a0, a1, a2, a3, a4, a5, a6] => {
                let p = |s: &str| Fp::new(s.parse::<u32>().unwrap());
                let r = Fp7([p(a0), p(a1), p(a2), p(a3), p(a4), p(a5), p(a6)]).frob();
                format!(
                    "{} {} {} {} {} {} {}",
                    r.0[0].0, r.0[1].0, r.0[2].0, r.0[3].0, r.0[4].0, r.0[5].0, r.0[6].0
                )
            }
            ["sp8_fusion", sb] => {
                let b = sb.parse::<u32>().unwrap();
                let s = sp8_u32(b);
                let h27 = sp8_u32(b >> 2) + sp8_u32(b >> 7);
                let h17 = sp8_u32(b >> 1) + sp8_u32(b >> 7);
                format!("{} {} {}", s, h27, h17)
            }
            ["frame_absorb", st_hex, tag_s, data_hex] => {
                let st = parse_hex(st_hex).unwrap();
                let tag: u8 = tag_s.parse().unwrap();
                let data = parse_hex(data_hex).unwrap();
                let mut frame = Vec::with_capacity(st.len() + 9 + data.len());
                frame.extend_from_slice(&st);
                frame.push(tag);
                frame.extend_from_slice(&(data.len() as u64).to_le_bytes());
                frame.extend_from_slice(&data);
                to_hex(&frame)
            }
            ["frame_sks_step", br_s, salt_hex, step_s, y_hex] => {
                let br: u8 = br_s.parse().unwrap();
                let salt = parse_hex(salt_hex).unwrap();
                let step: u32 = step_s.parse().unwrap();
                let y = parse_hex(y_hex).unwrap();
                let mut frame = Vec::with_capacity(55);
                frame.push(0x10u8 + br);
                frame.extend_from_slice(&salt);
                frame.extend_from_slice(&step.to_le_bytes());
                frame.extend_from_slice(&y);
                to_hex(&frame)
            }
            ["bchks_line48", sn, sr, ssq, sm] => {
                let n: u64 = sn.parse().unwrap();
                let r: u64 = sr.parse().unwrap();
                let sq: u64 = ssq.parse().unwrap();
                let m: u32 = sm.parse().unwrap();
                bchks25_line_num48_dec(n, r, sq, m)
            }
            ["bitgkr_polys", sx] => {
                let x = Fp::new(sx.parse::<u32>().unwrap());
                format!("{} {} {}", eval_b1_fp(x).0, eval_b2_fp(x).0, eval_r8_fp(x).0)
            }
            ["bitgkr_gates", sx, sy, sz] => {
                let x = Fp::new(sx.parse::<u32>().unwrap());
                let y = Fp::new(sy.parse::<u32>().unwrap());
                let z = Fp::new(sz.parse::<u32>().unwrap());
                format!(
                    "{} {} {}",
                    gate_xor3_fp(x, y, z).0,
                    gate_ch_fp(x, y, z).0,
                    gate_maj_fp(x, y, z).0
                )
            }
            _ => format!("ERR unknown command: {}", trimmed),
        };
        writeln!(stdout, "{}", reply).unwrap();
        stdout.flush().unwrap();
    }
}
