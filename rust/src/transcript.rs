//! Domain-separated SHA-256 Fiat-Shamir Transcript + 18-Core ARMv8 `FEAT_SHA256` PoW Grinder!

use crate::koala::{Fp, Fp5, KOALA_P};
use crate::sha::sha256;
use crate::sha_hw::sha256_compress_fast;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

#[derive(Clone)]
pub struct Transcript {
    state: [u8; 32],
    counter: u64,
}

impl Transcript {
    pub fn new(domain_sep: &[u8]) -> Self {
        Transcript {
            state: sha256(domain_sep),
            counter: 0,
        }
    }

    pub fn absorb_bytes(&mut self, tag: u8, data: &[u8]) {
        let mut buf = Vec::with_capacity(32 + 1 + 8 + data.len());
        buf.extend_from_slice(&self.state);
        buf.push(tag);
        buf.extend_from_slice(&(data.len() as u64).to_le_bytes());
        buf.extend_from_slice(data);
        self.state = sha256(&buf);
        self.counter = 0;
    }

    pub fn absorb_fp5(&mut self, tag: u8, x: Fp5) {
        let mut bytes = [0u8; 20];
        for i in 0..5 {
            bytes[4 * i..4 * i + 4].copy_from_slice(&x.0[i].0.to_le_bytes());
        }
        self.absorb_bytes(tag, &bytes);
    }

    pub fn squeeze_bytes32(&mut self) -> [u8; 32] {
        let mut block = [0u8; 64];
        block[0..32].copy_from_slice(&self.state);
        block[32..40].copy_from_slice(&self.counter.to_le_bytes());
        block[40] = 0x80;
        block[62] = 0x01;
        block[63] = 0x40; // 40 bytes = 320 bits = 0x0140
        let mut st = SHA256_IV;
        sha256_compress_fast(&mut st, &block);
        self.counter += 1;
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
        }
        out
    }

    /// Squeeze a uniform KoalaBear `Fp` element via rejection sampling (zero bias!).
    pub fn challenge_fp(&mut self) -> Fp {
        loop {
            let b = self.squeeze_bytes32();
            for chunk in b.chunks_exact(4) {
                let v = u32::from_le_bytes(chunk.try_into().unwrap()) & 0x7FFF_FFFF;
                if v < KOALA_P {
                    return Fp(v);
                }
            }
        }
    }

    /// Squeeze a uniform `Fp5` challenge element via unbiased rejection sampling.
    pub fn challenge_fp5(&mut self) -> Fp5 {
        Fp5([
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
        ])
    }

    /// Squeeze a uniform nonzero `Fp5` challenge element (`∈ F_{p^5} \ {0}`) via unbiased rejection sampling.
    /// Used for Gruen's `eq`-factored sumcheck weights `tau_i` so `tau_i^{-1}` is always well-defined.
    pub fn challenge_fp5_nonzero(&mut self) -> Fp5 {
        loop {
            let v = self.challenge_fp5();
            if v != Fp5::ZERO {
                return v;
            }
        }
    }

    /// Squeeze `count` uniform query indices in `0 .. (1 << bits)`.
    pub fn challenge_indices(&mut self, count: usize, bits: u32) -> Vec<usize> {
        let mask = (1u32 << bits) - 1;
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            let b = self.squeeze_bytes32();
            for ch in b.chunks_exact(4) {
                if out.len() == count {
                    break;
                }
                let idx = (u32::from_le_bytes(ch.try_into().unwrap()) & mask) as usize;
                out.push(idx);
            }
        }
        out
    }

    /// Check if `nonce` satisfies `pow_bits` leading zero bits on `SHA256_compress(state || nonce)`.
    #[inline]
    pub fn check_pow_raw(state: &[u8; 32], nonce: u64, pow_bits: u32) -> bool {
        if pow_bits == 0 {
            return true;
        }
        let mut block = [0u8; 64];
        block[0..32].copy_from_slice(state);
        block[32..40].copy_from_slice(&nonce.to_le_bytes());
        block[40] = 0x80;
        block[62] = 0x01;
        block[63] = 0x40;
        let mut st = SHA256_IV;
        sha256_compress_fast(&mut st, &block);
        let leading = if st[0] == 0 {
            32 + st[1].leading_zeros()
        } else {
            st[0].leading_zeros()
        };
        leading >= pow_bits
    }

    /// 18-Core ARMv8 Hardware `FEAT_SHA256` PoW Grinder!
    /// Finds a `nonce` with `>= pow_bits` leading zero bits in milliseconds, then absorbs it!
    pub fn grind_pow(&mut self, pow_bits: u32) -> u64 {
        if pow_bits == 0 {
            self.absorb_bytes(0xEE, &0u64.to_le_bytes());
            return 0;
        }
        let state = self.state;
        let found = AtomicBool::new(false);
        let winner = AtomicU64::new(0);
        let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

        thread::scope(|s| {
            for tid in 0..n_threads {
                let found_ref = &found;
                let winner_ref = &winner;
                s.spawn(move || {
                    let mut nonce = tid as u64;
                    let stride = n_threads as u64;
                    let mut block = [0u8; 64];
                    block[0..32].copy_from_slice(&state);
                    block[40] = 0x80;
                    block[62] = 0x01;
                    block[63] = 0x40;

                    loop {
                        // Batch 4096 checks between atomic flag loads for maximum M5 Pro pipeline throughput!
                        for _ in 0..4096 {
                            block[32..40].copy_from_slice(&nonce.to_le_bytes());
                            let mut st = SHA256_IV;
                            sha256_compress_fast(&mut st, &block);
                            let leading = if st[0] == 0 {
                                32 + st[1].leading_zeros()
                            } else {
                                st[0].leading_zeros()
                            };
                            if leading >= pow_bits {
                                if !found_ref.swap(true, Ordering::Relaxed) {
                                    winner_ref.store(nonce, Ordering::Relaxed);
                                }
                                return;
                            }
                            nonce += stride;
                        }
                        if found_ref.load(Ordering::Relaxed) {
                            return;
                        }
                    }
                });
            }
        });

        let nonce = winner.load(Ordering::Relaxed);
        debug_assert!(Self::check_pow_raw(&state, nonce, pow_bits));
        self.absorb_bytes(0xEE, &nonce.to_le_bytes());
        nonce
    }

    /// Independent verifier PoW check (1 single hardware SHA-256 compression!).
    pub fn verify_pow(&mut self, nonce: u64, pow_bits: u32) -> Result<(), &'static str> {
        if !Self::check_pow_raw(&self.state, nonce, pow_bits) {
            return Err("transcript: invalid PoW nonce");
        }
        self.absorb_bytes(0xEE, &nonce.to_le_bytes());
        Ok(())
    }
}
