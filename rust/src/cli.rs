//! Standalone `prove` and `verify` CLI for `bip32-pq-opt` (Zero External Dependencies!).
//!
//! Supports:
//! - Claim v1 (exact 72-byte `roasbeef/bip32-pq-zkp` journal)
//! - Claim v2 (112-byte BIP-341 Taproot spend-bound journal with `sighash_digest`, `sighash_type`, `input_index`)
//! - `claim.json` artifact schema compatible with `roasbeef/bip32-pq-zkp/docs/claim.md`
//! - Strict security-profile validation in `verify` (re-checks Lean 4 WHIR soundness bounds on every round!)

use crate::bip32::HARDENED;
use crate::bip86_full_circuit::{
    build_full_bip86_r1cs_with_binding, build_verifier_bip86_circuit_structure, SpendBindingV2,
};
use crate::koala::Fp;
use crate::octopus_merkle::verify_merkle_node_iv;
use crate::rng::{zeroize_bytes, zeroize_fp};
use crate::secp256k1::WindowedGTable8;
use crate::spartan_whir::{
    auto_whir_single_config, spartan_whir_prove, spartan_whir_verify, zk_required_log_w,
};
use crate::whir_opt::{min_queries_exact, round_soundness_margin, Regime, SecurityModel};
use crate::whir_pcs::WhirConfig;
use std::collections::BTreeMap;
use std::fs;
use std::process;
use std::time::Instant;

const SOTA_SUCCINCT_SEAL_BYTES: f64 = 222_668.0;

#[derive(Clone, Copy, Debug)]
struct ProfileSpec {
    name: &'static str,
    description: &'static str,
    regime: Regime,
    model: SecurityModel,
    target_bits: u32,
    digest_bytes: usize,
}

fn parse_profile(name: &str) -> Result<ProfileSpec, String> {
    match name {
        "pq100" | "pq100-johnson" => Ok(ProfileSpec {
            name: "pq100",
            description: "100-bit PQ-QROM query-round Johnson bound + union margin (256-bit SHA-256, ~136.7-bit F_p^5 field soundness, true ZK)",
            regime: Regime::JohnsonBound,
            model: SecurityModel::QuantumQROM,
            target_bits: 100,
            digest_bytes: 32,
        }),
        "cl128" | "cl128-johnson" => Ok(ProfileSpec {
            name: "cl128",
            description: "128-bit Classical ROM end-to-end Johnson bound + union margin (256-bit SHA-256, ~136.7-bit F_p^5 field soundness, true ZK)",
            regime: Regime::JohnsonBound,
            model: SecurityModel::ClassicalROM,
            target_bits: 128,
            digest_bytes: 32,
        }),
        "cap128" | "cl128-capacity" => Ok(ProfileSpec {
            name: "cap128",
            description: "128-bit Classical ROM end-to-end Capacity bound + union margin (192-bit SHA-256, ~136.7-bit F_p^5 field soundness, true ZK)",
            regime: Regime::CapacityBound,
            model: SecurityModel::ClassicalROM,
            target_bits: 128,
            digest_bytes: 24,
        }),
        _ => Err(format!(
            "unknown profile '{}' (expected one of: pq100, cl128, cap128)",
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

/// Parse BIP-86 path string `m/86'/coin'/acct'/change/index` (supports `'` or `h` for hardened).
fn parse_bip86_path(path_str: &str) -> Result<[u32; 5], String> {
    let trimmed = path_str.trim();
    let body = trimmed
        .strip_prefix("m/")
        .or_else(|| trimmed.strip_prefix("M/"))
        .ok_or_else(|| format!("path '{}' must start with 'm/'", path_str))?;
    let parts: Vec<&str> = body.split('/').collect();
    if parts.len() != 5 {
        return Err(format!(
            "BIP-86 path must have 5 components m/86'/coin'/acct'/change/idx, got {}",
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
    if out[0] != (86 | HARDENED) {
        return Err("BIP-86 requires component 0 == 86'".into());
    }
    if (out[1] & HARDENED) == 0 || (out[2] & HARDENED) == 0 {
        return Err("BIP-86 requires coin' and account' components to be hardened".into());
    }
    if out[3] > 1 {
        return Err("BIP-86 requires change component in {0, 1}".into());
    }
    if (out[4] & HARDENED) != 0 {
        return Err("BIP-86 requires address index component to be unhardened".into());
    }
    Ok(out)
}

fn format_u32_array(xs: &[u32]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn format_usize_array(xs: &[usize]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn render_claim_json(
    profile: ProfileSpec,
    claim_version: u32,
    claim_flags: u32,
    seed_len_bytes: usize,
    journal: &[u8],
    spend_v2: Option<&SpendBindingV2>,
    proof_bytes: usize,
    cfg: &WhirConfig,
) -> String {
    let taproot_key = to_hex(&journal[8..40]);
    let path_commit = to_hex(&journal[40..72]);
    let journal_hex = to_hex(journal);

    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"schema_version\": {},\n", claim_version));
    s.push_str("  \"prover_system\": \"bip32-pq-opt/zk-spartan-logup-gkr-whir-v6-fp5\",\n");
    s.push_str(&format!("  \"security_profile\": \"{}\",\n", profile.name));
    s.push_str(&format!("  \"security_description\": \"{}\",\n", profile.description));
    s.push_str(&format!("  \"claim_version\": {},\n", claim_version));
    s.push_str(&format!("  \"claim_flags\": {},\n", claim_flags));
    s.push_str("  \"require_bip86\": true,\n");
    s.push_str(&format!("  \"seed_len_bytes\": {},\n", seed_len_bytes));
    s.push_str(&format!("  \"taproot_output_key\": \"{}\",\n", taproot_key));
    s.push_str(&format!("  \"path_commitment\": \"{}\",\n", path_commit));
    if let Some(v2) = spend_v2 {
        s.push_str(&format!("  \"sighash_digest\": \"{}\",\n", to_hex(&v2.sighash_digest)));
        s.push_str(&format!("  \"sighash_type\": {},\n", v2.sighash_type));
        s.push_str(&format!("  \"input_index\": {},\n", v2.input_index));
    }
    s.push_str(&format!("  \"journal_hex\": \"{}\",\n", journal_hex));
    s.push_str(&format!("  \"journal_size_bytes\": {},\n", journal.len()));
    s.push_str(&format!("  \"proof_seal_bytes\": {},\n", proof_bytes));
    s.push_str("  \"receipt_encoding\": \"raw-zk-spartan-gkr-whir-v6-fp5\",\n");
    s.push_str(&format!("  \"whir_num_vars\": {},\n", cfg.num_vars));
    s.push_str(&format!("  \"whir_digest_bytes\": {},\n", cfg.digest_bytes));
    s.push_str(&format!("  \"whir_ood_samples\": {},\n", cfg.ood_samples));
    s.push_str(&format!("  \"whir_fold_ks\": {},\n", format_u32_array(&cfg.fold_ks)));
    s.push_str(&format!("  \"whir_inv_rate_log2s\": {},\n", format_u32_array(&cfg.inv_rate_log2s)));
    s.push_str(&format!("  \"whir_queries\": {},\n", format_usize_array(&cfg.queries)));
    s.push_str(&format!("  \"whir_pow_bits\": {}\n", format_u32_array(&cfg.pow_bits)));
    s.push_str("}\n");
    s
}

// ============================================================================
// Strict Zero-Dependency RFC-8259 Recursive-Descent JSON Parser
// Rejects duplicate keys, embedded-key spoofing, invalid escapes, type mismatches,
// excessive nesting, and trailing bytes!
// ============================================================================

#[derive(Debug)]
enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_root_object(input: &'a str) -> Result<BTreeMap<String, JsonValue>, String> {
        let mut p = Self::new(input);
        p.skip_ws();
        let val = p.parse_value(0)?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(format!("trailing bytes in claim.json at offset {}", p.pos));
        }
        match val {
            JsonValue::Object(map) => Ok(map),
            _ => Err("claim.json root must be a JSON object".into()),
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > 32 {
            return Err("JSON nesting depth limit exceeded".into());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => self.parse_string().map(JsonValue::Str),
            Some(b't') => {
                self.expect_literal(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect_literal(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            Some(b'n') => {
                self.expect_literal(b"null")?;
                Ok(JsonValue::Null)
            }
            Some(b'-') | Some(b'0'..=b'9') => self.parse_number().map(JsonValue::Number),
            Some(ch) => Err(format!(
                "unexpected byte '{}' (0x{:02x}) at offset {}",
                ch as char, ch, self.pos
            )),
            None => Err("unexpected EOF in claim.json".into()),
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '{'
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected JSON object key string at offset {}", self.pos));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' after key '{}' at offset {}", key, self.pos));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON key '{}' in claim.json", key));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' in JSON object at offset {}", self.pos)),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            let val = self.parse_value(depth)?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(format!("expected ',' or ']' in JSON array at offset {}", self.pos)),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    if self.pos >= self.bytes.len() {
                        return Err("unterminated escape sequence in JSON string".into());
                    }
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0C'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err("truncated \\uXXXX escape in JSON string".into());
                            }
                            let hex_s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| "invalid UTF-8 in \\u escape".to_string())?;
                            let code = u16::from_str_radix(hex_s, 16)
                                .map_err(|_| format!("invalid \\u escape '{}'", hex_s))?;
                            self.pos += 4;
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| format!("unsupported UTF-16 surrogate \\u{:04x}", code))?;
                            out.push(ch);
                        }
                        _ => return Err(format!("invalid JSON escape '\\{}'", esc as char)),
                    }
                }
                0x00..=0x1F => {
                    return Err(format!("unescaped control byte 0x{:02x} in JSON string", b));
                }
                _ => {
                    // Valid UTF-8 slice: since `input` was `&str`, back up 1 byte and decode a full char!
                    self.pos -= 1;
                    let s = std::str::from_utf8(&self.bytes[self.pos..])
                        .map_err(|_| "invalid UTF-8 in JSON string".to_string())?;
                    let ch = s.chars().next().ok_or("unexpected EOF in JSON string")?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_number(&mut self) -> Result<String, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid JSON number at offset {}", start)),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid JSON fraction at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e') | Some(b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid JSON exponent at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(std::str::from_utf8(&self.bytes[start..self.pos])
            .unwrap()
            .to_string())
    }
}

fn json_req_str<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str) -> Result<&'a str, String> {
    match obj.get(key) {
        Some(JsonValue::Str(s)) => Ok(s.as_str()),
        Some(_) => Err(format!("claim.json key '{}' must be a JSON string", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_req_bool(obj: &BTreeMap<String, JsonValue>, key: &str) -> Result<bool, String> {
    match obj.get(key) {
        Some(JsonValue::Bool(b)) => Ok(*b),
        Some(_) => Err(format!("claim.json key '{}' must be a JSON boolean", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_req_u32(obj: &BTreeMap<String, JsonValue>, key: &str) -> Result<u32, String> {
    match obj.get(key) {
        Some(JsonValue::Number(n)) => {
            if !n.bytes().all(|b| b.is_ascii_digit()) {
                return Err(format!("claim.json key '{}' must be a non-negative integer, got '{}'", key, n));
            }
            n.parse::<u32>()
                .map_err(|_| format!("claim.json integer out of u32 range for '{}': {}", key, n))
        }
        Some(_) => Err(format!("claim.json key '{}' must be a JSON integer", key)),
        None => Err(format!("claim.json missing key '{}'", key)),
    }
}

fn json_req_u32_vec(obj: &BTreeMap<String, JsonValue>, key: &str) -> Result<Vec<u32>, String> {
    let arr = match obj.get(key) {
        Some(JsonValue::Array(a)) => a,
        Some(_) => Err(format!("claim.json key '{}' must be a JSON array", key))?,
        None => Err(format!("claim.json missing key '{}'", key))?,
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        match item {
            JsonValue::Number(n) if n.bytes().all(|b| b.is_ascii_digit()) => {
                out.push(
                    n.parse::<u32>()
                        .map_err(|_| format!("claim.json array integer out of u32 range in '{}'", key))?,
                );
            }
            _ => {
                return Err(format!(
                    "claim.json array '{}' must contain only non-negative integers",
                    key
                ));
            }
        }
    }
    Ok(out)
}

/// Strictly verify that the WHIR parameters in `claim.json` satisfy the exact Lean 4 soundness
/// inequalities for the claimed security profile (prevents downgrade attacks via tampered claim.json!).
fn validate_whir_cfg_soundness(profile: ProfileSpec, cfg: &WhirConfig, expected_log_w: u32) -> Result<(), String> {
    if cfg.num_vars != expected_log_w {
        return Err(format!("whir_num_vars {} != expected {}", cfg.num_vars, expected_log_w));
    }
    if cfg.digest_bytes < profile.digest_bytes || cfg.digest_bytes > 32 {
        return Err(format!(
            "whir_digest_bytes {} violates profile '{}' minimum {}",
            cfg.digest_bytes, profile.name, profile.digest_bytes
        ));
    }
    if cfg.ood_samples < 2 {
        return Err("whir_ood_samples must be >= 2".into());
    }
    let n_r = cfg.fold_ks.len();
    if n_r == 0 || cfg.inv_rate_log2s.len() != n_r || cfg.queries.len() != n_r || cfg.pow_bits.len() != n_r {
        return Err("inconsistent WHIR round array lengths".into());
    }
    let mut cur_vars = cfg.num_vars;
    let mut prev_dom = u32::MAX;
    for r in 0..n_r {
        let k = cfg.fold_ks[r];
        let inv_r = cfg.inv_rate_log2s[r];
        let q = cfg.queries[r] as u32;
        let pow = cfg.pow_bits[r];
        if k == 0 || k >= cur_vars {
            return Err(format!("invalid fold_k={} at round {}", k, r));
        }
        let dom = cur_vars + inv_r;
        if dom > 27 || dom <= k {
            return Err(format!("invalid domain_log2={} at round {}", dom, r));
        }
        if r > 0 && dom >= prev_dom {
            return Err(format!("domain_log2 must strictly shrink at round {}", r));
        }
        let eff_target = profile.target_bits + round_soundness_margin(n_r, profile.regime);
        let min_q = min_queries_exact(profile.regime, profile.model, inv_r, pow, eff_target);
        if q < min_q {
            return Err(format!(
                "round {} queries {} < Lean soundness minimum {} (profile='{}', eff_target={}, r={}, pow={})",
                r, q, min_q, profile.name, eff_target, inv_r, pow
            ));
        }
        prev_dom = dom;
        cur_vars -= k;
    }
    if cur_vars < 3 || cur_vars > 8 {
        return Err(format!("invalid final_vars={} (must be in 3..=8)", cur_vars));
    }
    Ok(())
}

pub fn print_usage() {
    println!("bip32-pq-opt — Ultra-Compact Post-Quantum BIP-32/BIP-86 Taproot Wallet Rescue STARK");
    println!();
    println!("USAGE:");
    println!("  bip32-pq-opt bench [--strict] [--full-pow] [--emit-lean <path>]");
    println!("  bip32-pq-opt prove --seed <hex> [--path \"m/86'/0'/0'/0/0\"] [--profile pq100|cl128|cap128]");
    println!("                     [--sighash <64-hex> [--sighash-type <u32>] [--input-index <u32>]]");
    println!("                     [--out-proof proof.bin] [--out-claim claim.json]");
    println!("  bip32-pq-opt verify --proof <proof.bin> --claim <claim.json>");
    println!();
    println!("SECURITY PROFILES (all FULL PoW + True Zero-Knowledge in prove/verify):");
    println!("  pq100   100-bit PQ-QROM query-round Johnson bound + union margin (256-bit SHA-256) [default]");
    println!("  cl128   128-bit Classical ROM query-round Johnson bound + union margin (256-bit SHA-256)");
    println!("  cap128  128-bit Classical ROM query-round Capacity bound + union margin (192-bit SHA-256)");
}

fn flag_val(args: &[String], name: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == name).map(|w| w[1].clone())
}

pub fn run_prove_cmd(args: &[String], g_table: &WindowedGTable8, hw_mhps: f64) {
    verify_merkle_node_iv();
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
    let path_str = flag_val(args, "--path").unwrap_or_else(|| "m/86'/0'/0'/0/0".to_string());
    let path = parse_bip86_path(&path_str).unwrap_or_else(|e| {
        eprintln!("error parsing --path: {}", e);
        process::exit(2);
    });
    let profile_name = flag_val(args, "--profile").unwrap_or_else(|| "pq100".to_string());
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
            .map(|s| s.parse::<u32>().expect("invalid --sighash-type"))
            .unwrap_or(0);
        let input_index = flag_val(args, "--input-index")
            .map(|s| s.parse::<u32>().expect("invalid --input-index"))
            .unwrap_or(0);
        SpendBindingV2 {
            sighash_digest: digest,
            sighash_type,
            input_index,
        }
    });

    let t_total = Instant::now();
    let seed_len = seed.len();
    let (mut cs, journal, pub_inputs) =
        build_full_bip86_r1cs_with_binding(&seed, &path, spend_v2.as_ref(), g_table);
    // Zeroize raw private seed bytes as soon as the R1CS witness is populated!
    zeroize_bytes(&mut seed);
    let log_w = zk_required_log_w(&cs);

    // FULL PoW ALWAYS in CLI prove mode!
    let (cfg, _cand) = auto_whir_single_config(
        profile.name,
        log_w,
        profile.regime,
        profile.model,
        profile.target_bits,
        profile.digest_bytes,
        hw_mhps,
        2600.0,
        None,
    );
    let (proof, st) = spartan_whir_prove(&cs, &journal, &cfg);
    // Zeroize private R1CS witness vector immediately after proof generation!
    zeroize_fp(&mut cs.z);

    // Self-check before writing artifacts (witness-oblivious: cs.z is already wiped!)
    spartan_whir_verify(&cs, &journal, &pub_inputs, &cfg, &proof)
        .expect("internal error: generated proof failed self-verification");

    let claim_version = u32::from_le_bytes(journal[0..4].try_into().unwrap());
    let claim_flags = u32::from_le_bytes(journal[4..8].try_into().unwrap());
    let claim_json = render_claim_json(
        profile,
        claim_version,
        claim_flags,
        seed_len,
        &journal,
        spend_v2.as_ref(),
        proof.len(),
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
    println!("=== bip32-pq-opt PROVE COMPLETE (FULL PoW) ===");
    println!("  Profile            : {} ({})", profile.name, profile.description);
    println!(
        "  Claim Version      : v{} ({} B journal{})",
        claim_version,
        journal.len(),
        if claim_version == 2 { ", BIP-341 sighash-bound" } else { ", roasbeef v1 compatible" }
    );
    println!("  Taproot Output Key : {}", to_hex(&journal[8..40]));
    println!("  Path Commitment    : {}", to_hex(&journal[40..72]));
    if let Some(ref v2) = spend_v2 {
        println!(
            "  BIP-341 Sighash    : {} (type={}, input={})",
            to_hex(&v2.sighash_digest),
            v2.sighash_type,
            v2.input_index
        );
    }
    println!(
        "  Proof Size         : {} B ({:.2} KB) -> {:.2}x smaller than roasbeef Succinct SOTA (222,668 B)",
        proof.len(),
        proof.len() as f64 / 1024.0,
        SOTA_SUCCINCT_SEAL_BYTES / (proof.len() as f64)
    );
    println!("  Proving Time       : {:.1} ms (total incl. circuit build: {:.1} ms)", st.prove_ms, total_ms);
    println!("  Artifacts Written  : {} & {}", out_proof, out_claim);
}

pub fn run_verify_cmd(args: &[String], g_table: &WindowedGTable8) {
    verify_merkle_node_iv();
    let proof_path = flag_val(args, "--proof").unwrap_or_else(|| {
        eprintln!("error: --proof <proof.bin> is required");
        process::exit(2);
    });
    let claim_path = flag_val(args, "--claim").unwrap_or_else(|| {
        eprintln!("error: --claim <claim.json> is required");
        process::exit(2);
    });

    let proof = fs::read(&proof_path).unwrap_or_else(|e| {
        eprintln!("error reading {}: {}", proof_path, e);
        process::exit(1);
    });
    let claim_str = fs::read_to_string(&claim_path).unwrap_or_else(|e| {
        eprintln!("error reading {}: {}", claim_path, e);
        process::exit(1);
    });

    let res: Result<(String, u32, String, String, f64, f64), String> = (|| {
        let obj = JsonParser::parse_root_object(&claim_str)?;
        let profile_str = json_req_str(&obj, "security_profile")?;
        let profile = parse_profile(profile_str)?;
        let claim_version = json_req_u32(&obj, "claim_version")?;
        let claim_flags = json_req_u32(&obj, "claim_flags")?;
        let require_bip86 = json_req_bool(&obj, "require_bip86")?;
        if !require_bip86 {
            return Err("require_bip86 must be true".into());
        }
        let seed_len = json_req_u32(&obj, "seed_len_bytes")? as usize;
        if !(16..=64).contains(&seed_len) {
            return Err(format!("invalid seed_len_bytes {}", seed_len));
        }
        let taproot_key = json_req_str(&obj, "taproot_output_key")?.to_string();
        let path_commit = json_req_str(&obj, "path_commitment")?.to_string();
        let journal_hex = json_req_str(&obj, "journal_hex")?;
        let journal = parse_hex(journal_hex)?;

        // Cross-check claim.json fields against raw journal bytes!
        let (expected_jlen, expected_flags) = match claim_version {
            1 => (72usize, 1u32),
            2 => (112usize, 3u32),
            v => return Err(format!("unsupported claim_version {}", v)),
        };
        if claim_flags != expected_flags {
            return Err(format!(
                "claim_flags {} != expected {} for v{}",
                claim_flags, expected_flags, claim_version
            ));
        }
        if journal.len() != expected_jlen {
            return Err(format!(
                "journal len {} != expected {} for v{}",
                journal.len(),
                expected_jlen,
                claim_version
            ));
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
            if to_hex(&journal[72..104]) != sh.to_lowercase() {
                return Err("journal sighash_digest mismatch".into());
            }
            if u32::from_le_bytes(journal[104..108].try_into().unwrap()) != sht {
                return Err("journal sighash_type mismatch".into());
            }
            if u32::from_le_bytes(journal[108..112].try_into().unwrap()) != inp {
                return Err("journal input_index mismatch".into());
            }
        }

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

        let cfg = WhirConfig {
            name: profile.name,
            num_vars,
            digest_bytes,
            ood_samples,
            fold_ks,
            inv_rate_log2s,
            queries,
            pow_bits,
        };

        // Reconstruct public circuit structure WITHOUT touching any private seed or path!
        let t_setup = Instant::now();
        let cs_pub = build_verifier_bip86_circuit_structure(seed_len, claim_version, g_table);
        let setup_ms = t_setup.elapsed().as_secs_f64() * 1000.0;
        let expected_log_w = zk_required_log_w(&cs_pub);

        // Enforce Lean 4 WHIR soundness bounds for the claimed security profile!
        validate_whir_cfg_soundness(profile, &cfg, expected_log_w)?;

        let pub_inputs: Vec<Fp> = journal[0..72].iter().map(|&b| Fp::new(b as u32)).collect();
        let t_verify = Instant::now();
        spartan_whir_verify(&cs_pub, &journal, &pub_inputs, &cfg, &proof)
            .map_err(|e| format!("cryptographic proof verification failed: {}", e))?;
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;

        Ok((
            profile.name.to_string(),
            claim_version,
            taproot_key,
            path_commit,
            verify_ms,
            setup_ms,
        ))
    })();

    match res {
        Ok((prof, ver, key, comm, verify_ms, setup_ms)) => {
            println!("=== bip32-pq-opt VERIFY PASS ===");
            println!("  Profile            : {} (Lean 4 WHIR soundness bounds checked)", prof);
            println!("  Claim Version      : v{}", ver);
            println!("  Taproot Output Key : {}", key);
            println!("  Path Commitment    : {}", comm);
            println!("  Proof Size         : {} B ({:.2} KB)", proof.len(), proof.len() as f64 / 1024.0);
            println!("  Verification Time  : {:.2} ms (public circuit setup: {:.1} ms)", verify_ms, setup_ms);
        }
        Err(msg) => {
            eprintln!("VERIFY FAIL: {}", msg);
            process::exit(1);
        }
    }
}

/// Deterministic 128+ case panic-freedom fuzz battery for the RFC-8259 JSON parser:
/// wraps every parse in `catch_unwind` to guarantee malformed, truncated, deeply nested,
/// duplicate-key, integer-overflow, oversized (100 KB), and binary inputs NEVER panic.
pub fn run_json_parser_fuzz_selftest() {
    let corpus: &[&str] = &[
        "", " ", "null", "true", "false", "[]", "123", "\"str\"", "{", "}", "{{}}",
        "{\"a\":1,\"a\":2}", "{\"a\":1}{}", "{\"a\":1,}", "{\"a\":}", "{\"a\":\"\\u12\"}",
        "{\"a\":\"\\x00\"}", "{\"a\":\"unterminated", "{\"a\":01}", "{\"a\":-}", "{\"a\":1.}",
        "{\"a\":1e}", "{\"a\":1e+}", "{\"a\":\x01}", "[1,2,]", "{\"k\":true} trailing",
        "{\"whir_num_vars\":999999999999999999999999999}",
        "{\"whir_num_vars\":-1}",
    ];
    for &bad in corpus {
        let res = std::panic::catch_unwind(|| JsonParser::parse_root_object(bad));
        assert!(res.is_ok(), "JSON parser panicked on corpus input: {:?}", bad);
        if bad.starts_with("{\"whir_num_vars\":") {
            let obj = res.unwrap().expect("valid JSON syntax");
            assert!(json_req_u32(&obj, "whir_num_vars").is_err());
        } else {
            assert!(res.unwrap().is_err(), "JSON parser must reject malformed input: {:?}", bad);
        }
    }
    // Excessive nesting depth (> 32) and 100 KB oversized malformed JSON must reject without panic
    let deep = format!("{}{}", "[".repeat(64), "]".repeat(64));
    assert!(std::panic::catch_unwind(|| JsonParser::parse_root_object(&deep)).unwrap().is_err());
    let deep_obj = format!("{}1{}", "{\"a\":".repeat(48), "}".repeat(48));
    assert!(std::panic::catch_unwind(|| JsonParser::parse_root_object(&deep_obj)).unwrap().is_err());
    let huge = format!("{{\"k\":\"{}\"", "A".repeat(100_000));
    assert!(std::panic::catch_unwind(|| JsonParser::parse_root_object(&huge)).unwrap().is_err());

    // 100 deterministic pseudo-random byte-mutated JSON strings
    let valid = "{\"claim_version\":1,\"whir_queries\":[26,15,13],\"taproot_output_key\":\"aa\"}";
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    for case in 0..100usize {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut bytes = valid.as_bytes().to_vec();
        match case % 4 {
            0 => {
                let cut = (state as usize) % bytes.len();
                bytes.truncate(cut);
            }
            1 => {
                for k in 0..3 {
                    let pos = ((state >> (8 * k)) as usize) % bytes.len();
                    bytes[pos] = ((state >> (24 + 8 * k)) as u8) & 0x7F;
                }
            }
            2 => {
                bytes.pop();
                bytes.extend_from_slice(b",\"claim_version\":2}");
            }
            _ => {
                bytes.extend_from_slice(b" garbage");
            }
        }
        if let Ok(s) = std::str::from_utf8(&bytes) {
            let r = std::panic::catch_unwind(|| JsonParser::parse_root_object(s));
            assert!(r.is_ok(), "JSON parser panicked on fuzz case {}", case);
        }
    }
}
