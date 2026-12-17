//! Official BIP-32 / BIP-86 Taproot key derivation & exact `roasbeef/bip32-pq-zkp` public claim.

use crate::secp256k1::{
    fn_add_with_quotient, point_add_ref, scalar_mul_ref, AffinePoint, WindowedGTable8, SECP_G,
    SECP_N, U256,
};
use crate::sha::{
    bitcoin_seed_hmac_midstates, hmac_sha512, hmac_sha512_with_midstates, sha256,
    tagged_hash_taptweak_fast, taptweak_midstate,
};

pub const HARDENED: u32 = 0x8000_0000;

#[derive(Clone, Debug)]
pub struct Bip86Claim {
    pub version: u32,
    pub flags: u32,
    pub taproot_output_x: [u8; 32],
    pub path_commitment: [u8; 32],
}

impl Bip86Claim {
    /// Exact 72-byte binary journal layout matching `roasbeef/bip32-pq-zkp/claim_support.go`:
    /// `[0..4] version (le32) | [4..8] flags (le32) | [8..40] TaprootOutputKey | [40..72] PathCommitment`
    pub fn to_journal_72(&self) -> [u8; 72] {
        let mut j = [0u8; 72];
        j[0..4].copy_from_slice(&self.version.to_le_bytes());
        j[4..8].copy_from_slice(&self.flags.to_le_bytes());
        j[8..40].copy_from_slice(&self.taproot_output_x);
        j[40..72].copy_from_slice(&self.path_commitment);
        j
    }
}

/// Exact `roasbeef/bip32-pq-zkp` path commitment:
/// `SHA256("bip32-pq-zkp:path:v1" || len(p)-le32 || each_component_le32)`.
pub fn compute_path_commitment(path: &[u32]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(20 + 4 + 4 * path.len());
    buf.extend_from_slice(b"bip32-pq-zkp:path:v1");
    buf.extend_from_slice(&(path.len() as u32).to_le_bytes());
    for &comp in path {
        buf.extend_from_slice(&comp.to_le_bytes());
    }
    sha256(&buf)
}

#[derive(Clone, Debug)]
pub struct Bip86Derived {
    pub master_k: U256,
    pub master_c: [u8; 32],
    pub final_k: U256,
    pub internal_pt: AffinePoint,
    pub internal_was_odd: bool,
    pub tweak_t: U256,
    pub output_pt: AffinePoint,
    pub claim: Bip86Claim,
}

/// Reference BIP-32 + BIP-86 derivation using standard double-and-add (for cross-checking).
pub fn derive_bip86_reference(seed: &[u8], path: &[u32]) -> Bip86Derived {
    let i0 = hmac_sha512(b"Bitcoin seed", seed);
    let mut k = U256::from_be_bytes(&i0[0..32].try_into().unwrap());
    let mut c: [u8; 32] = i0[32..64].try_into().unwrap();
    assert!(!k.is_zero() && k.lt(&SECP_N));
    let master_k = k;
    let master_c = c;

    for &idx in path {
        let mut data = [0u8; 37];
        if idx >= HARDENED {
            data[0] = 0x00;
            data[1..33].copy_from_slice(&k.to_be_bytes());
        } else {
            let pub_pt = scalar_mul_ref(k, SECP_G).unwrap();
            data[0..33].copy_from_slice(&pub_pt.ser_compressed());
        }
        data[33..37].copy_from_slice(&idx.to_be_bytes());
        let i_next = hmac_sha512(&c, &data);
        let il = U256::from_be_bytes(&i_next[0..32].try_into().unwrap());
        assert!(il.lt(&SECP_N));
        let (k_next, _) = fn_add_with_quotient(il, k);
        assert!(!k_next.is_zero());
        k = k_next;
        c = i_next[32..64].try_into().unwrap();
    }

    let raw_int = scalar_mul_ref(k, SECP_G).unwrap();
    let (internal_pt, internal_was_odd) = raw_int.normalize_even_y();
    let mid = taptweak_midstate();
    let tweak_bytes = tagged_hash_taptweak_fast(mid, &internal_pt.x.to_be_bytes());
    let tweak_t = U256::from_be_bytes(&tweak_bytes);
    assert!(tweak_t.lt(&SECP_N));
    let t_g = scalar_mul_ref(tweak_t, SECP_G).unwrap();
    let output_pt = point_add_ref(Some(internal_pt), Some(t_g)).unwrap();

    let claim = Bip86Claim {
        version: 1,
        flags: 1, // require_bip86
        taproot_output_x: output_pt.x.to_be_bytes(),
        path_commitment: compute_path_commitment(path),
    };

    Bip86Derived {
        master_k,
        master_c,
        final_k: k,
        internal_pt,
        internal_was_odd,
        tweak_t,
        output_pt,
        claim,
    }
}

/// Fast circuit-aligned BIP-86 derivation using:
/// 1. Precomputed `"Bitcoin seed"` HMAC-SHA512 midstates (2 SHA-512 compressions instead of 4!)
/// 2. Precomputed `"TapTweak"` SHA-256 midstate (1 SHA-256 compression instead of 2!)
/// 3. Precomputed 8-bit offset-basepoint fixed-base `G` table (ONLY unconditional affine chord adds!)
pub fn derive_bip86_circuit_aligned(
    seed: &[u8],
    path: &[u32],
    g_table: &WindowedGTable8,
    seed_midstates: ([u64; 8], [u64; 8]),
    taptweak_mid: [u32; 8],
) -> (Bip86Derived, usize, Vec<(U256, U256, u8, U256)>, Vec<(AffinePoint, AffinePoint, U256, AffinePoint)>) {
    let i0 = hmac_sha512_with_midstates(seed_midstates.0, seed_midstates.1, seed);
    let mut k = U256::from_be_bytes(&i0[0..32].try_into().unwrap());
    let mut c: [u8; 32] = i0[32..64].try_into().unwrap();
    assert!(!k.is_zero() && k.lt(&SECP_N));
    let master_k = k;
    let master_c = c;

    let mut scalar_adds = Vec::with_capacity(path.len());
    let mut all_chords = Vec::with_capacity(140);
    let mut cur_pub: Option<AffinePoint> = None;

    for &idx in path {
        let mut data = [0u8; 37];
        if idx >= HARDENED {
            data[0] = 0x00;
            data[1..33].copy_from_slice(&k.to_be_bytes());
        } else {
            // Compute public point for unhardened derivation via fixed-base table
            let pt = match cur_pub {
                None => {
                    let (p, tr) = g_table.scalar_mul_add_witness(None, k);
                    all_chords.extend(tr);
                    p
                }
                Some(p) => p,
            };
            cur_pub = Some(pt);
            data[0..33].copy_from_slice(&pt.ser_compressed());
        }
        data[33..37].copy_from_slice(&idx.to_be_bytes());
        let i_next = hmac_sha512(&c, &data);
        let il = U256::from_be_bytes(&i_next[0..32].try_into().unwrap());
        assert!(il.lt(&SECP_N));
        let (k_next, q_mod_n) = fn_add_with_quotient(il, k);
        assert!(!k_next.is_zero());
        scalar_adds.push((il, k, q_mod_n, k_next));

        // If we already have `cur_pub = k * G`, update incrementally: `P_next = cur_pub + il * G`!
        if let Some(prev_p) = cur_pub {
            let (p_next, tr) = g_table.scalar_mul_add_witness(Some(prev_p), il);
            all_chords.extend(tr);
            cur_pub = Some(p_next);
        }
        k = k_next;
        c = i_next[32..64].try_into().unwrap();
    }

    let raw_int = match cur_pub {
        Some(p) => p,
        None => {
            let (p, tr) = g_table.scalar_mul_add_witness(None, k);
            all_chords.extend(tr);
            p
        }
    };
    let (internal_pt, internal_was_odd) = raw_int.normalize_even_y();
    let tweak_bytes = tagged_hash_taptweak_fast(taptweak_mid, &internal_pt.x.to_be_bytes());
    let tweak_t = U256::from_be_bytes(&tweak_bytes);
    assert!(tweak_t.lt(&SECP_N));
    let (output_pt, tr_q) = g_table.scalar_mul_add_witness(Some(internal_pt), tweak_t);
    all_chords.extend(tr_q);

    let claim = Bip86Claim {
        version: 1,
        flags: 1,
        taproot_output_x: output_pt.x.to_be_bytes(),
        path_commitment: compute_path_commitment(path),
    };

    let n_chords = all_chords.len();
    (
        Bip86Derived {
            master_k,
            master_c,
            final_k: k,
            internal_pt,
            internal_was_odd,
            tweak_t,
            output_pt,
            claim,
        },
        n_chords,
        scalar_adds,
        all_chords,
    )
}

pub fn hex_to_bytes(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    assert!(b.len() % 2 == 0);
    (0..b.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

pub fn bytes_to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

/// Fast check of BOTH canonical SOTA vectors (`roasbeef/bip32-pq-zkp` BIP-32 Vector 1 + BIP-86 `abandon...about`)
/// using the circuit-aligned fixed-base path (`< 2 ms`!).
pub fn verify_canonical_vectors_fast(g_table: &WindowedGTable8) -> bool {
    let seed_mid = bitcoin_seed_hmac_midstates();
    let tt_mid = taptweak_midstate();
    let path0 = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, 0];

    // 1. Exact `roasbeef/bip32-pq-zkp` built-in default test vector (BIP-32 Vector 1, 16-byte seed)
    let roasbeef_seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let (rb, _, _, _) = derive_bip86_circuit_aligned(&roasbeef_seed, &path0, g_table, seed_mid, tt_mid);
    assert_eq!(
        bytes_to_hex(&rb.claim.taproot_output_x),
        "00324bf6fa47a8d70cb5519957dd54a02b385c0ead8e4f92f9f07f992b288ee6",
        "roasbeef/bip32-pq-zkp canonical vector Taproot output key mismatch!"
    );
    assert_eq!(
        bytes_to_hex(&rb.claim.path_commitment),
        "4c7de33d397de2c231e7c2a7f53e5b581ee3c20073ea79ee4afaab56de11f74b"
    );
    assert_eq!(rb.claim.to_journal_72().len(), 72);

    // 2. Official BIP-86 mnemonic vector (`abandon ... about`, 64-byte BIP-39 seed -> bc1p5cyxnuxm...)
    let bip86_seed = hex_to_bytes(
        "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
         a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
    );
    let (b86, _, _, _) = derive_bip86_circuit_aligned(&bip86_seed, &path0, g_table, seed_mid, tt_mid);
    assert_eq!(
        bytes_to_hex(&b86.claim.taproot_output_x),
        "a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c"
    );

    // 3. Odd-y internal key coverage (`m/86'/0'/0'/0/2` or check `0..4`)
    let mut saw_even = !b86.internal_was_odd;
    let mut saw_odd = b86.internal_was_odd;
    for i in 1u32..5 {
        let p = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, i];
        let (cc, _, _, _) = derive_bip86_circuit_aligned(&bip86_seed, &p, g_table, seed_mid, tt_mid);
        if cc.internal_was_odd { saw_odd = true; } else { saw_even = true; }
    }
    assert!(saw_even && saw_odd);
    true
}

/// Full cross-check against slow reference double-and-add across 10 paths (`~90 ms`).
pub fn verify_official_bip86_vectors(g_table: &WindowedGTable8) -> bool {
    verify_canonical_vectors_fast(g_table);
    let seed = hex_to_bytes(
        "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
         a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
    );
    let seed_mid = bitcoin_seed_hmac_midstates();
    let tt_mid = taptweak_midstate();

    for i in 0u32..10 {
        let p = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, i];
        let rr = derive_bip86_reference(&seed, &p);
        let (cc, _, _, _) = derive_bip86_circuit_aligned(&seed, &p, g_table, seed_mid, tt_mid);
        assert_eq!(rr.claim.taproot_output_x, cc.claim.taproot_output_x);
        assert_eq!(rr.claim.to_journal_72(), cc.claim.to_journal_72());
    }
    true
}

// ============================================================================
// Multi-Lane BIP-32 Claims, Legacy BIP-44/49/84, Multi-UTXO Batching, and
// Opt-In Post-ECC-Disabled Reduced Statements (Claim v3)
// ============================================================================

/// Claim v3 flag bitmasks (`journal[4..8]`, little-endian u32).
pub const CLAIM_V3_FLAG_FULL_ZK: u32 = 1 << 0;
pub const CLAIM_V3_FLAG_SPEND_V2: u32 = 1 << 1;
pub const CLAIM_V3_FLAG_BATCH: u32 = 1 << 2;
/// Explicitly marks a **post-ECC-disabled reduced statement** (reveals leaf scalar or hardened account key).
/// Mutually exclusive with `CLAIM_V3_FLAG_FULL_ZK`; strictly rejected unless `--allow-post-ecc-reduced` is passed!
pub const CLAIM_V3_FLAG_POST_ECC_REDUCED: u32 = 1 << 3;

/// Canonical lane identifiers bound into both Claim v3 (`journal[8..12]`) and `BPQVK004` (`vk.bin` header).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum StatementLane {
    /// Standard full-ZK BIP-86 Taproot (`m/86'/coin'/acct'/change/idx` -> `x(Q) [32 B]`), Claim v1/v2.
    Bip86 = 0,
    /// Full-ZK legacy P2PKH (`m/44'/coin'/acct'/change/idx` -> compressed `P5 [33 B]`), Claim v3.
    Bip44 = 1,
    /// Full-ZK legacy P2SH-P2WPKH (`m/49'/coin'/acct'/change/idx` -> compressed `P5 [33 B]`), Claim v3.
    Bip49 = 2,
    /// Full-ZK native SegWit v0 P2WPKH (`m/84'/coin'/acct'/change/idx` -> compressed `P5 [33 B]`), Claim v3.
    Bip84 = 3,
    /// Full-ZK same-seed multi-UTXO batch BIP-86 (`N × x(Q_i) [32*N B]`), Claim v3.
    BatchBip86 = 4,
    /// Full-ZK same-seed multi-UTXO batch BIP-44 (`N × P5_i [33*N B]`), Claim v3.
    BatchBip44 = 5,
    /// Full-ZK same-seed multi-UTXO batch BIP-49 (`N × P5_i [33*N B]`), Claim v3.
    BatchBip49 = 6,
    /// Full-ZK same-seed multi-UTXO batch BIP-84 (`N × P5_i [33*N B]`), Claim v3.
    BatchBip84 = 7,
    /// Post-ECC-disabled reduced lane: `seed -> untweaked leaf scalar k5 [32 B]`, Claim v3 (`0x08` flag).
    ReducedLeafScalar = 16,
    /// Post-ECC-disabled reduced lane: `seed -> (k3 [32 B] || c3 [32 B])` at `m/purpose'/coin'/acct'`, Claim v3 (`0x08` flag).
    ReducedHardenedXpriv = 17,
    /// Post-ECC-disabled reduced lane: `seed -> (compressed P3 [33 B] || c3 [32 B])` at `m/purpose'/coin'/acct'`, Claim v3 (`0x08` flag).
    ReducedHardenedXpub = 18,
}

impl StatementLane {
    pub fn from_id(id: u32) -> Option<Self> {
        match id {
            0 => Some(Self::Bip86),
            1 => Some(Self::Bip44),
            2 => Some(Self::Bip49),
            3 => Some(Self::Bip84),
            4 => Some(Self::BatchBip86),
            5 => Some(Self::BatchBip44),
            6 => Some(Self::BatchBip49),
            7 => Some(Self::BatchBip84),
            16 => Some(Self::ReducedLeafScalar),
            17 => Some(Self::ReducedHardenedXpriv),
            18 => Some(Self::ReducedHardenedXpub),
            _ => None,
        }
    }

    pub fn from_cli_name(name: &str) -> Option<Self> {
        match name {
            "bip86" => Some(Self::Bip86),
            "bip44" => Some(Self::Bip44),
            "bip49" => Some(Self::Bip49),
            "bip84" => Some(Self::Bip84),
            "batch-bip86" => Some(Self::BatchBip86),
            "batch-bip44" => Some(Self::BatchBip44),
            "batch-bip49" => Some(Self::BatchBip49),
            "batch-bip84" => Some(Self::BatchBip84),
            "leaf-scalar" => Some(Self::ReducedLeafScalar),
            "hardened-xpriv" => Some(Self::ReducedHardenedXpriv),
            "hardened-xpub" => Some(Self::ReducedHardenedXpub),
            _ => None,
        }
    }

    pub fn cli_name(self) -> &'static str {
        match self {
            Self::Bip86 => "bip86",
            Self::Bip44 => "bip44",
            Self::Bip49 => "bip49",
            Self::Bip84 => "bip84",
            Self::BatchBip86 => "batch-bip86",
            Self::BatchBip44 => "batch-bip44",
            Self::BatchBip49 => "batch-bip49",
            Self::BatchBip84 => "batch-bip84",
            Self::ReducedLeafScalar => "leaf-scalar",
            Self::ReducedHardenedXpriv => "hardened-xpriv",
            Self::ReducedHardenedXpub => "hardened-xpub",
        }
    }

    pub fn is_reduced(self) -> bool {
        matches!(
            self,
            Self::ReducedLeafScalar | Self::ReducedHardenedXpriv | Self::ReducedHardenedXpub
        )
    }

    pub fn is_batch(self) -> bool {
        matches!(
            self,
            Self::BatchBip86 | Self::BatchBip44 | Self::BatchBip49 | Self::BatchBip84
        )
    }

    pub fn is_taproot_batch(self) -> bool {
        matches!(self, Self::BatchBip86)
    }

    pub fn default_purpose(self) -> u32 {
        match self {
            Self::Bip86 | Self::BatchBip86 | Self::ReducedLeafScalar | Self::ReducedHardenedXpriv | Self::ReducedHardenedXpub => 86,
            Self::Bip44 | Self::BatchBip44 => 44,
            Self::Bip49 | Self::BatchBip49 => 49,
            Self::Bip84 | Self::BatchBip84 => 84,
        }
    }

    pub fn output_item_bytes(self) -> usize {
        match self {
            Self::Bip86 | Self::BatchBip86 | Self::ReducedLeafScalar => 32,
            Self::Bip44 | Self::Bip49 | Self::Bip84 | Self::BatchBip44 | Self::BatchBip49 | Self::BatchBip84 => 33,
            Self::ReducedHardenedXpriv => 64,
            Self::ReducedHardenedXpub => 65,
        }
    }
}

/// Complete reference BIP-32 derivation for any 5-hop standard path `m/purpose'/coin'/acct'/change/idx`,
/// exposing intermediate hardened account `(k3, c3, P3)` as well as leaf `(k5, P5)` and Taproot `Q`.
#[derive(Clone, Debug)]
pub struct Bip32FullDerived {
    pub k3: U256,
    pub c3: [u8; 32],
    pub p3: AffinePoint,
    pub k5: U256,
    pub p5: AffinePoint,
    pub p5_compressed: [u8; 33],
    pub taproot_q_x: [u8; 32],
    pub path_commitment_5: [u8; 32],
    pub path_commitment_3: [u8; 32],
}

pub fn derive_bip32_5hop_reference(seed: &[u8], path: &[u32; 5]) -> Bip32FullDerived {
    let i0 = hmac_sha512(b"Bitcoin seed", seed);
    let mut k = U256::from_be_bytes(&i0[0..32].try_into().unwrap());
    let mut c: [u8; 32] = i0[32..64].try_into().unwrap();
    assert!(!k.is_zero() && k.lt(&SECP_N));

    let mut k3 = k;
    let mut c3 = c;
    let mut p3 = SECP_G;

    for (idx_pos, &idx) in path.iter().enumerate() {
        let mut data = [0u8; 37];
        if idx >= HARDENED {
            data[0] = 0x00;
            data[1..33].copy_from_slice(&k.to_be_bytes());
        } else {
            let pub_pt = scalar_mul_ref(k, SECP_G).unwrap();
            data[0..33].copy_from_slice(&pub_pt.ser_compressed());
        }
        data[33..37].copy_from_slice(&idx.to_be_bytes());
        let i_next = hmac_sha512(&c, &data);
        let il = U256::from_be_bytes(&i_next[0..32].try_into().unwrap());
        assert!(il.lt(&SECP_N));
        let (k_next, _) = fn_add_with_quotient(il, k);
        assert!(!k_next.is_zero());
        k = k_next;
        c = i_next[32..64].try_into().unwrap();
        if idx_pos == 2 {
            k3 = k;
            c3 = c;
            p3 = scalar_mul_ref(k3, SECP_G).unwrap();
        }
    }

    let p5 = scalar_mul_ref(k, SECP_G).unwrap();
    let p5_compressed = p5.ser_compressed();
    let (internal_pt, _) = p5.normalize_even_y();
    let tweak_bytes = tagged_hash_taptweak_fast(taptweak_midstate(), &internal_pt.x.to_be_bytes());
    let tweak_t = U256::from_be_bytes(&tweak_bytes);
    assert!(tweak_t.lt(&SECP_N));
    let t_g = scalar_mul_ref(tweak_t, SECP_G).unwrap();
    let q_pt = point_add_ref(Some(internal_pt), Some(t_g)).unwrap();

    Bip32FullDerived {
        k3,
        c3,
        p3,
        k5: k,
        p5,
        p5_compressed,
        taproot_q_x: q_pt.x.to_be_bytes(),
        path_commitment_5: compute_path_commitment(path),
        path_commitment_3: compute_path_commitment(&path[0..3]),
    }
}

/// Fallible plaintext BIP-32 unhardened public derivation `CKDpub((P, c), idx)` for verifier checking
/// of post-ECC-disabled `hardened-xpub` statements (never panics on untrusted payloads!).
pub fn try_ckdpub_unhardened_ref(
    pub_pt: AffinePoint,
    chain_code: &[u8; 32],
    idx: u32,
) -> Result<(AffinePoint, [u8; 32]), String> {
    if idx >= HARDENED {
        return Err("CKDpub requires unhardened index < 2^31".into());
    }
    let mut data = [0u8; 37];
    data[0..33].copy_from_slice(&pub_pt.ser_compressed());
    data[33..37].copy_from_slice(&idx.to_be_bytes());
    let i_next = hmac_sha512(chain_code, &data);
    let il = U256::from_be_bytes(&i_next[0..32].try_into().unwrap());
    if !il.lt(&SECP_N) {
        return Err("CKDpub derived il >= secp256k1 order n".into());
    }
    let il_g = scalar_mul_ref(il, SECP_G).ok_or("CKDpub il*G is point at infinity")?;
    let child_pt = point_add_ref(Some(pub_pt), Some(il_g)).ok_or("CKDpub child point is infinity")?;
    let child_c: [u8; 32] = i_next[32..64].try_into().unwrap();
    Ok((child_pt, child_c))
}

/// Plaintext BIP-32 unhardened public derivation `CKDpub((P, c), idx)`.
pub fn ckdpub_unhardened_ref(pub_pt: AffinePoint, chain_code: &[u8; 32], idx: u32) -> (AffinePoint, [u8; 32]) {
    try_ckdpub_unhardened_ref(pub_pt, chain_code, idx).expect("valid CKDpub derivation")
}

/// Fallible plaintext BIP-32 unhardened private derivation `CKDpriv((k, c), idx)` for verifier checking
/// of post-ECC-disabled `hardened-xpriv` statements (never panics on untrusted payloads!).
pub fn try_ckdpriv_unhardened_ref(
    k: U256,
    chain_code: &[u8; 32],
    idx: u32,
) -> Result<(U256, AffinePoint, [u8; 32]), String> {
    if idx >= HARDENED {
        return Err("unhardened CKDpriv requires idx < 2^31".into());
    }
    if k.is_zero() || !k.lt(&SECP_N) {
        return Err("CKDpriv parent scalar out of range".into());
    }
    let pub_pt = scalar_mul_ref(k, SECP_G).ok_or("CKDpriv parent k*G is infinity")?;
    let mut data = [0u8; 37];
    data[0..33].copy_from_slice(&pub_pt.ser_compressed());
    data[33..37].copy_from_slice(&idx.to_be_bytes());
    let i_next = hmac_sha512(chain_code, &data);
    let il = U256::from_be_bytes(&i_next[0..32].try_into().unwrap());
    if !il.lt(&SECP_N) {
        return Err("CKDpriv derived il >= secp256k1 order n".into());
    }
    let (k_next, _) = fn_add_with_quotient(il, k);
    if k_next.is_zero() {
        return Err("CKDpriv derived zero child key".into());
    }
    let p_next = scalar_mul_ref(k_next, SECP_G).ok_or("CKDpriv child k*G is infinity")?;
    let c_next: [u8; 32] = i_next[32..64].try_into().unwrap();
    Ok((k_next, p_next, c_next))
}

/// Plaintext BIP-32 unhardened private derivation `CKDpriv((k, c), idx)`.
pub fn ckdpriv_unhardened_ref(k: U256, chain_code: &[u8; 32], idx: u32) -> (U256, AffinePoint, [u8; 32]) {
    try_ckdpriv_unhardened_ref(k, chain_code, idx).expect("valid unhardened CKDpriv derivation")
}

/// Canonical batch path commitment matching `build_batch_bip32_r1cs`:
/// `SHA256("bip32-pq-zkp:batch-path:v1" || N_le32 || p0_le32 || p1_le32 || p2_le32 || (change_i_le32 || idx_i_le32)...)`.
pub fn compute_batch_path_commitment(prefix3: &[u32; 3], leaves: &[(u32, u32)]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(26 + 4 + 12 + 8 * leaves.len());
    buf.extend_from_slice(b"bip32-pq-zkp:batch-path:v1");
    buf.extend_from_slice(&(leaves.len() as u32).to_le_bytes());
    for &p in prefix3 {
        buf.extend_from_slice(&p.to_le_bytes());
    }
    for &(ch, idx) in leaves {
        buf.extend_from_slice(&ch.to_le_bytes());
        buf.extend_from_slice(&idx.to_le_bytes());
    }
    sha256(&buf)
}

/// Canonical binary SHA-256 Merkle root over a batch's `N` public output payloads:
/// leaf `i` = `SHA256("bip32-pq-zkp:output-leaf:v1" || i_le32 || output_i)`,
/// internal = `SHA256("bip32-pq-zkp:output-node:v1" || left || right)` (duplicating odd right node).
pub fn compute_outputs_merkle_root(outputs: &[&[u8]]) -> [u8; 32] {
    assert!(!outputs.is_empty(), "batch outputs must be non-empty");
    let mut level: Vec<[u8; 32]> = outputs
        .iter()
        .enumerate()
        .map(|(i, out)| {
            let mut buf = Vec::with_capacity(28 + 4 + out.len());
            buf.extend_from_slice(b"bip32-pq-zkp:output-leaf:v1");
            buf.extend_from_slice(&(i as u32).to_le_bytes());
            buf.extend_from_slice(out);
            sha256(&buf)
        })
        .collect();
    while level.len() > 1 {
        let mut next = Vec::with_capacity((level.len() + 1) / 2);
        let mut i = 0usize;
        while i < level.len() {
            let left = level[i];
            let right = if i + 1 < level.len() { level[i + 1] } else { left };
            let mut buf = [0u8; 27 + 64];
            buf[..27].copy_from_slice(b"bip32-pq-zkp:output-node:v1");
            buf[27..59].copy_from_slice(&left);
            buf[59..91].copy_from_slice(&right);
            next.push(sha256(&buf));
            i += 2;
        }
        level = next;
    }
    level[0]
}
