//! Official BIP-32 / BIP-86 Taproot key derivation & exact `roasbeef/bip32-pq-zkp` public claim.

use crate::rng::{zeroize_bytes, zeroize_u64};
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

impl Bip86Derived {
    /// Wipe all private scalar/chaincode material (`master_k`, `master_c`, `final_k`, `tweak_t`)
    /// using volatile writes + compiler fence after the public journal has been extracted.
    pub fn zeroize_secrets(&mut self) {
        zeroize_u64(&mut self.master_k.0);
        zeroize_bytes(&mut self.master_c);
        zeroize_u64(&mut self.final_k.0);
        zeroize_u64(&mut self.tweak_t.0);
    }
}

/// Reference BIP-32 + BIP-86 derivation using standard double-and-add (for cross-checking).
pub fn derive_bip86_reference(seed: &[u8], path: &[u32]) -> Bip86Derived {
    let mut i0 = hmac_sha512(b"Bitcoin seed", seed);
    let mut k = U256::from_be_bytes(&i0[0..32].try_into().unwrap());
    let mut c: [u8; 32] = i0[32..64].try_into().unwrap();
    zeroize_bytes(&mut i0);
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
        let mut i_next = hmac_sha512(&c, &data);
        zeroize_bytes(&mut data);
        let il = U256::from_be_bytes(&i_next[0..32].try_into().unwrap());
        assert!(il.lt(&SECP_N));
        let (k_next, _) = fn_add_with_quotient(il, k);
        assert!(!k_next.is_zero());
        k = k_next;
        c = i_next[32..64].try_into().unwrap();
        zeroize_bytes(&mut i_next);
    }
    zeroize_bytes(&mut c);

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
