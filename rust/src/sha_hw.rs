//! Hardware-accelerated ARMv8.2 SHA-256 compression (`FEAT_SHA256` on Apple Silicon M5 Pro)
//! in pure Rust (`std::arch::aarch64`) with zero external crate dependencies.
//! Cross-checked bit-for-bit against scalar FIPS 180-4 `sha::sha256_compress`.

use crate::sha::sha256_compress;
use std::thread;
use std::time::Instant;

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn sha256_compress_arm_hw(state: &mut [u32; 8], block: &[u8; 64]) {
    use std::arch::aarch64::*;

    let abcd_orig = vld1q_u32(state.as_ptr());
    let efgh_orig = vld1q_u32(state.as_ptr().add(4));
    let mut abcd = abcd_orig;
    let mut efgh = efgh_orig;

    // Load 64-byte block and byte-swap each 32-bit lane (big-endian -> u32)
    let mut m0 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr())));
    let mut m1 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr().add(16))));
    let mut m2 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr().add(32))));
    let mut m3 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr().add(48))));

    macro_rules! round4 {
        ($m:expr, $k_idx:expr) => {{
            let kv = vld1q_u32(K.as_ptr().add($k_idx));
            let wk = vaddq_u32($m, kv);
            let tmp = abcd;
            abcd = vsha256hq_u32(abcd, efgh, wk);
            efgh = vsha256h2q_u32(efgh, tmp, wk);
        }};
    }

    macro_rules! sched4 {
        ($m0:expr, $m1:expr, $m2:expr, $m3:expr) => {{
            $m0 = vsha256su0q_u32($m0, $m1);
            $m0 = vsha256su1q_u32($m0, $m2, $m3);
        }};
    }

    // Rounds 0..15
    round4!(m0, 0);
    round4!(m1, 4);
    round4!(m2, 8);
    round4!(m3, 12);

    // Rounds 16..31
    sched4!(m0, m1, m2, m3); round4!(m0, 16);
    sched4!(m1, m2, m3, m0); round4!(m1, 20);
    sched4!(m2, m3, m0, m1); round4!(m2, 24);
    sched4!(m3, m0, m1, m2); round4!(m3, 28);

    // Rounds 32..47
    sched4!(m0, m1, m2, m3); round4!(m0, 32);
    sched4!(m1, m2, m3, m0); round4!(m1, 36);
    sched4!(m2, m3, m0, m1); round4!(m2, 40);
    sched4!(m3, m0, m1, m2); round4!(m3, 44);

    // Rounds 48..63
    sched4!(m0, m1, m2, m3); round4!(m0, 48);
    sched4!(m1, m2, m3, m0); round4!(m1, 52);
    sched4!(m2, m3, m0, m1); round4!(m2, 56);
    sched4!(m3, m0, m1, m2); round4!(m3, 60);

    abcd = vaddq_u32(abcd, abcd_orig);
    efgh = vaddq_u32(efgh, efgh_orig);
    vst1q_u32(state.as_mut_ptr(), abcd);
    vst1q_u32(state.as_mut_ptr().add(4), efgh);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse4.1,ssse3")]
unsafe fn sha256_compress_x86_shani(state: &mut [u32; 8], block: &[u8; 64]) {
    use std::arch::x86_64::*;

    let shuf_mask = _mm_set_epi64x(0x0c0d0e0f08090a0bu64 as i64, 0x0405060700010203u64 as i64);

    // Pack [a,b,c,d] and [e,f,g,h] into SHA-NI lane order state0=[f,e,b,a], state1=[h,g,d,c]
    let tmp = _mm_loadu_si128(state.as_ptr() as *const __m128i);
    let mut state1 = _mm_loadu_si128(state.as_ptr().add(4) as *const __m128i);
    let tmp = _mm_shuffle_epi32(tmp, 0xB1); // [b,a,d,c]
    state1 = _mm_shuffle_epi32(state1, 0x1B); // [h,g,f,e]
    let mut state0 = _mm_alignr_epi8(tmp, state1, 8); // [f,e,b,a]
    state1 = _mm_blend_epi16(state1, tmp, 0xF0); // [h,g,d,c]
    let abef_save = state0;
    let cdgh_save = state1;

    let mut msg0 = _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr() as *const __m128i), shuf_mask);
    let mut msg1 = _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr().add(16) as *const __m128i), shuf_mask);
    let mut msg2 = _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr().add(32) as *const __m128i), shuf_mask);
    let mut msg3 = _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr().add(48) as *const __m128i), shuf_mask);

    macro_rules! rounds4 {
        ($m:expr, $k_idx:expr) => {{
            let kv = _mm_loadu_si128(K.as_ptr().add($k_idx) as *const __m128i);
            let mut msg = _mm_add_epi32($m, kv);
            state1 = _mm_sha256rnds2_epu32(state1, state0, msg);
            msg = _mm_shuffle_epi32(msg, 0x0E);
            state0 = _mm_sha256rnds2_epu32(state0, state1, msg);
        }};
    }

    macro_rules! sched4 {
        ($m0:expr, $m1:expr, $m2:expr, $m3:expr) => {{
            $m0 = _mm_sha256msg1_epu32($m0, $m1);
            let t = _mm_alignr_epi8($m3, $m2, 4);
            $m0 = _mm_add_epi32($m0, t);
            $m0 = _mm_sha256msg2_epu32($m0, $m3);
        }};
    }

    rounds4!(msg0, 0);
    rounds4!(msg1, 4);
    rounds4!(msg2, 8);
    rounds4!(msg3, 12);

    sched4!(msg0, msg1, msg2, msg3); rounds4!(msg0, 16);
    sched4!(msg1, msg2, msg3, msg0); rounds4!(msg1, 20);
    sched4!(msg2, msg3, msg0, msg1); rounds4!(msg2, 24);
    sched4!(msg3, msg0, msg1, msg2); rounds4!(msg3, 28);

    sched4!(msg0, msg1, msg2, msg3); rounds4!(msg0, 32);
    sched4!(msg1, msg2, msg3, msg0); rounds4!(msg1, 36);
    sched4!(msg2, msg3, msg0, msg1); rounds4!(msg2, 40);
    sched4!(msg3, msg0, msg1, msg2); rounds4!(msg3, 44);

    sched4!(msg0, msg1, msg2, msg3); rounds4!(msg0, 48);
    sched4!(msg1, msg2, msg3, msg0); rounds4!(msg1, 52);
    sched4!(msg2, msg3, msg0, msg1); rounds4!(msg2, 56);
    sched4!(msg3, msg0, msg1, msg2); rounds4!(msg3, 60);

    state0 = _mm_add_epi32(state0, abef_save);
    state1 = _mm_add_epi32(state1, cdgh_save);
    let tmp = _mm_shuffle_epi32(state0, 0x1B); // [a,b,e,f]
    state1 = _mm_shuffle_epi32(state1, 0xB1); // [g,h,c,d]
    let out0 = _mm_blend_epi16(tmp, state1, 0xF0); // [a,b,c,d]
    let out1 = _mm_alignr_epi8(state1, tmp, 8); // [e,f,g,h]
    _mm_storeu_si128(state.as_mut_ptr() as *mut __m128i, out0);
    _mm_storeu_si128(state.as_mut_ptr().add(4) as *mut __m128i, out1);
}

#[inline]
pub fn sha256_compress_fast(state: &mut [u32; 8], block: &[u8; 64]) {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("sha2") {
            unsafe { sha256_compress_arm_hw(state, block) };
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("sha")
            && std::is_x86_feature_detected!("sse4.1")
            && std::is_x86_feature_detected!("ssse3")
        {
            unsafe { sha256_compress_x86_shani(state, block) };
            return;
        }
    }
    sha256_compress(state, block);
}

/// 2-to-1 SHA-256 Merkle node compression (64 bytes -> 32 bytes, unpadded fixed-length Davies-Meyer / compression).
#[inline]
pub fn sha256_compress_2to1(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[0..32].copy_from_slice(left);
    block[32..64].copy_from_slice(right);
    let mut st = SHA256_IV;
    sha256_compress_fast(&mut st, &block);
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
    }
    out
}

/// Cross-check hardware SHA-256 bit-for-bit against scalar FIPS 180-4 reference,
/// then measure REAL 18-core Apple Silicon hardware compression throughput (M compressions/sec)!
pub fn verify_and_benchmark_hw_sha256() -> f64 {
    // 1. Bit-exactness check vs scalar reference on multiple blocks
    for seed in 0u8..8 {
        let mut block = [0u8; 64];
        for i in 0..64 {
            block[i] = seed.wrapping_mul(37).wrapping_add(i as u8).wrapping_mul(13);
        }
        let mut st_ref = SHA256_IV;
        let mut st_hw = SHA256_IV;
        sha256_compress(&mut st_ref, &block);
        sha256_compress_fast(&mut st_hw, &block);
        assert_eq!(st_ref, st_hw, "ARMv8 HW SHA-256 mismatch vs scalar reference!");
    }

    // 2. Measure real parallel throughput across all available cores (~18M total compressions -> ~20-40ms!)
    let n_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
    let iters_per_thread: u64 = 1_000_000;
    let total_comps = (n_threads as u64) * iters_per_thread;

    let t0 = Instant::now();
    let mut sink = 0u32;
    thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for tid in 0..n_threads {
            handles.push(s.spawn(move || {
                let mut block = [0u8; 64];
                block[0..8].copy_from_slice(&(tid as u64).to_le_bytes());
                let mut st = SHA256_IV;
                for ctr in 0..iters_per_thread {
                    block[8..16].copy_from_slice(&ctr.to_le_bytes());
                    sha256_compress_fast(&mut st, &block);
                }
                st[0]
            }));
        }
        for h in handles {
            sink ^= h.join().unwrap();
        }
    });
    std::hint::black_box(sink);
    let secs = t0.elapsed().as_secs_f64();
    (total_comps as f64) / secs / 1e6 // M compressions/sec
}
