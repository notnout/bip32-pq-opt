//! Pure, audited SHA-256, SHA-512, HMAC-SHA512, and BIP-340 tagged-hash primitives
//! with exact compression counting (zero external crate dependencies).

use std::sync::atomic::{AtomicU64, Ordering};

static SHA256_COMPRESSIONS: AtomicU64 = AtomicU64::new(0);
static SHA512_COMPRESSIONS: AtomicU64 = AtomicU64::new(0);

pub fn reset_counters() {
    SHA256_COMPRESSIONS.store(0, Ordering::Relaxed);
    SHA512_COMPRESSIONS.store(0, Ordering::Relaxed);
}

pub fn get_counters() -> (u64, u64) {
    (
        SHA256_COMPRESSIONS.load(Ordering::Relaxed),
        SHA512_COMPRESSIONS.load(Ordering::Relaxed),
    )
}

// ============================================================================
// SHA-256 (FIPS 180-4)
// ============================================================================

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[inline]
pub fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    SHA256_COMPRESSIONS.fetch_add(1, Ordering::Relaxed);
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g; g = f; f = e; e = d.wrapping_add(t1);
        d = c; c = b; b = a; a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

pub fn sha256_with_iv(mut state: [u32; 8], prefix_bytes: u64, msg: &[u8]) -> [u8; 32] {
    let mut chunks = msg.chunks_exact(64);
    for ch in &mut chunks {
        let block: &[u8; 64] = ch.try_into().unwrap();
        sha256_compress(&mut state, block);
    }
    let rem = chunks.remainder();
    let total_bits = (prefix_bytes + msg.len() as u64) * 8;
    let mut block = [0u8; 64];
    block[..rem.len()].copy_from_slice(rem);
    block[rem.len()] = 0x80;
    if rem.len() >= 56 {
        sha256_compress(&mut state, &block);
        block = [0u8; 64];
    }
    block[56..64].copy_from_slice(&total_bits.to_be_bytes());
    sha256_compress(&mut state, &block);

    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&state[i].to_be_bytes());
    }
    out
}

pub fn sha256(msg: &[u8]) -> [u8; 32] {
    sha256_with_iv(SHA256_IV, 0, msg)
}

/// Precomputed SHA-256 midstate after hashing `SHA256("TapTweak") || SHA256("TapTweak")` (64 bytes).
/// Reduces BIP-86 TapTweak computation inside the ZK circuit to **1 single SHA-256 compression**!
pub fn taptweak_midstate() -> [u32; 8] {
    let tag = sha256(b"TapTweak");
    let mut block = [0u8; 64];
    block[..32].copy_from_slice(&tag);
    block[32..].copy_from_slice(&tag);
    let mut st = SHA256_IV;
    sha256_compress(&mut st, &block);
    st
}

pub fn tagged_hash_taptweak_fast(midstate: [u32; 8], x_only: &[u8; 32]) -> [u8; 32] {
    sha256_with_iv(midstate, 64, x_only)
}

// ============================================================================
// SHA-512 (FIPS 180-4) & HMAC-SHA512
// ============================================================================

const SHA512_IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

#[inline]
pub fn sha512_compress(state: &mut [u64; 8], block: &[u8; 128]) {
    SHA512_COMPRESSIONS.fetch_add(1, Ordering::Relaxed);
    let mut w = [0u64; 80];
    for i in 0..16 {
        w[i] = u64::from_be_bytes([
            block[8 * i],
            block[8 * i + 1],
            block[8 * i + 2],
            block[8 * i + 3],
            block[8 * i + 4],
            block[8 * i + 5],
            block[8 * i + 6],
            block[8 * i + 7],
        ]);
    }
    for i in 16..80 {
        let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
        let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA512_K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g; g = f; f = e; e = d.wrapping_add(t1);
        d = c; c = b; b = a; a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

pub fn sha512_with_iv(mut state: [u64; 8], prefix_bytes: u128, msg: &[u8]) -> [u8; 64] {
    let mut chunks = msg.chunks_exact(128);
    for ch in &mut chunks {
        let block: &[u8; 128] = ch.try_into().unwrap();
        sha512_compress(&mut state, block);
    }
    let rem = chunks.remainder();
    let total_bits: u128 = (prefix_bytes + msg.len() as u128) * 8;
    let mut block = [0u8; 128];
    block[..rem.len()].copy_from_slice(rem);
    block[rem.len()] = 0x80;
    if rem.len() >= 112 {
        sha512_compress(&mut state, &block);
        block = [0u8; 128];
    }
    block[112..128].copy_from_slice(&total_bits.to_be_bytes());
    sha512_compress(&mut state, &block);

    let mut out = [0u8; 64];
    for i in 0..8 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_be_bytes());
    }
    out
}

pub fn sha512(msg: &[u8]) -> [u8; 64] {
    sha512_with_iv(SHA512_IV, 0, msg)
}

pub fn hmac_sha512(key: &[u8], msg: &[u8]) -> [u8; 64] {
    let mut key_block = [0u8; 128];
    if key.len() > 128 {
        let kh = sha512(key);
        key_block[..64].copy_from_slice(&kh);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; 128];
    let mut opad = [0x5cu8; 128];
    for i in 0..128 {
        ipad[i] ^= key_block[i];
        opad[i] ^= key_block[i];
    }
    let mut inner_st = SHA512_IV;
    sha512_compress(&mut inner_st, &ipad);
    let inner = sha512_with_iv(inner_st, 128, msg);

    let mut outer_st = SHA512_IV;
    sha512_compress(&mut outer_st, &opad);
    sha512_with_iv(outer_st, 128, &inner)
}

/// Precomputed HMAC-SHA512 `ipad` and `opad` midstates for the constant BIP-32 key `"Bitcoin seed"`.
/// Cuts master key derivation from 4 SHA-512 compressions down to **2 SHA-512 compressions**!
pub fn bitcoin_seed_hmac_midstates() -> ([u64; 8], [u64; 8]) {
    let key = b"Bitcoin seed";
    let mut ipad = [0x36u8; 128];
    let mut opad = [0x5cu8; 128];
    for i in 0..key.len() {
        ipad[i] ^= key[i];
        opad[i] ^= key[i];
    }
    let mut inner_st = SHA512_IV;
    sha512_compress(&mut inner_st, &ipad);
    let mut outer_st = SHA512_IV;
    sha512_compress(&mut outer_st, &opad);
    (inner_st, outer_st)
}

pub fn hmac_sha512_with_midstates(
    inner_st: [u64; 8],
    outer_st: [u64; 8],
    msg: &[u8],
) -> [u8; 64] {
    let inner = sha512_with_iv(inner_st, 128, msg);
    sha512_with_iv(outer_st, 128, &inner)
}

// ============================================================================
// RIPEMD-160 (ISO/IEC 10118-3) & Bitcoin Hash160 (RIPEMD160(SHA256(x)))
// Zero external crate dependencies — used for plaintext BIP-44/49/84 script checks!
// ============================================================================

const RMD_RL: [usize; 80] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
    3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
    1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
    4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
];

const RMD_RR: [usize; 80] = [
    5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
    6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
    15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
    8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
    12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
];

const RMD_SL: [u32; 80] = [
    11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
    7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
    11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
    11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
    9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
];

const RMD_SR: [u32; 80] = [
    8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
    9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
    9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
    15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
    8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
];

fn ripemd160_compress(h: &mut [u32; 5], block: &[u8; 64]) {
    let mut x = [0u32; 16];
    for i in 0..16 {
        x[i] = u32::from_le_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
    }
    let [mut al, mut bl, mut cl, mut dl, mut el] = *h;
    let [mut ar, mut br, mut cr, mut dr, mut er] = *h;

    for j in 0..80 {
        let (fl, kl) = match j {
            0..=15 => (bl ^ cl ^ dl, 0x0000_0000u32),
            16..=31 => ((bl & cl) | ((!bl) & dl), 0x5a82_7999u32),
            32..=47 => ((bl | (!cl)) ^ dl, 0x6ed9_eba1u32),
            48..=63 => ((bl & dl) | (cl & (!dl)), 0x8f1b_bcdc_u32),
            _ => (bl ^ (cl | (!dl)), 0xa953_fd4eu32),
        };
        let tl = al
            .wrapping_add(fl)
            .wrapping_add(x[RMD_RL[j]])
            .wrapping_add(kl)
            .rotate_left(RMD_SL[j])
            .wrapping_add(el);
        al = el;
        el = dl;
        dl = cl.rotate_left(10);
        cl = bl;
        bl = tl;

        let (fr, kr) = match j {
            0..=15 => (br ^ (cr | (!dr)), 0x50a2_8be6u32),
            16..=31 => ((br & dr) | (cr & (!dr)), 0x5c4d_d124u32),
            32..=47 => ((br | (!cr)) ^ dr, 0x6d70_3ef3u32),
            48..=63 => ((br & cr) | ((!br) & dr), 0x7a6d_76e9u32),
            _ => (br ^ cr ^ dr, 0x0000_0000u32),
        };
        let tr = ar
            .wrapping_add(fr)
            .wrapping_add(x[RMD_RR[j]])
            .wrapping_add(kr)
            .rotate_left(RMD_SR[j])
            .wrapping_add(er);
        ar = er;
        er = dr;
        dr = cr.rotate_left(10);
        cr = br;
        br = tr;
    }

    let t = h[1].wrapping_add(cl).wrapping_add(dr);
    h[1] = h[2].wrapping_add(dl).wrapping_add(er);
    h[2] = h[3].wrapping_add(el).wrapping_add(ar);
    h[3] = h[4].wrapping_add(al).wrapping_add(br);
    h[4] = h[0].wrapping_add(bl).wrapping_add(cr);
    h[0] = t;
}

pub fn ripemd160(msg: &[u8]) -> [u8; 20] {
    let mut h: [u32; 5] = [
        0x6745_2301,
        0xefcd_ab89,
        0x98ba_dcfe,
        0x1032_5476,
        0xc3d2_e1f0,
    ];
    let mut chunks = msg.chunks_exact(64);
    for ch in &mut chunks {
        let block: &[u8; 64] = ch.try_into().unwrap();
        ripemd160_compress(&mut h, block);
    }
    let rem = chunks.remainder();
    let total_bits = (msg.len() as u64).wrapping_mul(8);
    let mut block = [0u8; 64];
    block[..rem.len()].copy_from_slice(rem);
    block[rem.len()] = 0x80;
    if rem.len() >= 56 {
        ripemd160_compress(&mut h, &block);
        block = [0u8; 64];
    }
    block[56..64].copy_from_slice(&total_bits.to_le_bytes());
    ripemd160_compress(&mut h, &block);

    let mut out = [0u8; 20];
    for i in 0..5 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_le_bytes());
    }
    out
}

/// Standard Bitcoin `Hash160(data) = RIPEMD160(SHA256(data))`.
pub fn hash160(data: &[u8]) -> [u8; 20] {
    ripemd160(&sha256(data))
}

/// Standard Bitcoin scriptPubKey commitment derived in plaintext from compressed 33-byte pubkey `P5`:
/// - `purpose = 44` (`P2PKH`): `76 a9 14 <Hash160(P5)> 88 ac` (25 B)
/// - `purpose = 49` (`P2SH-P2WPKH`): `a9 14 <Hash160(00 14 Hash160(P5))> 87` (23 B)
/// - `purpose = 84` (`P2WPKH`): `00 14 <Hash160(P5)>` (22 B)
pub fn legacy_script_pubkey(purpose: u32, pubkey33: &[u8; 33]) -> Vec<u8> {
    let h160 = hash160(pubkey33);
    match purpose {
        44 => {
            let mut spk = Vec::with_capacity(25);
            spk.extend_from_slice(&[0x76, 0xa9, 0x14]);
            spk.extend_from_slice(&h160);
            spk.extend_from_slice(&[0x88, 0xac]);
            spk
        }
        49 => {
            let mut redeem = [0u8; 22];
            redeem[0] = 0x00;
            redeem[1] = 0x14;
            redeem[2..22].copy_from_slice(&h160);
            let sh = hash160(&redeem);
            let mut spk = Vec::with_capacity(23);
            spk.extend_from_slice(&[0xa9, 0x14]);
            spk.extend_from_slice(&sh);
            spk.push(0x87);
            spk
        }
        84 => {
            let mut spk = Vec::with_capacity(22);
            spk.extend_from_slice(&[0x00, 0x14]);
            spk.extend_from_slice(&h160);
            spk
        }
        _ => panic!("legacy_script_pubkey expects purpose in {{44, 49, 84}}, got {}", purpose),
    }
}
