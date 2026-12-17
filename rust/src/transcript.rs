//! Domain-separated SHA-256 Fiat-Shamir Transcript + 18-Core ARMv8 `FEAT_SHA256` PoW Grinder
//! + 144-Bit State-Salted Single-Block `SKS-FS` / `μSKS-FS` + Nested Continuous Threshold PoW!

use crate::koala::{ExtField, Fp, Fp5, KOALA_P};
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
        self.absorb_ext(tag, x);
    }

    pub fn absorb_ext<E: ExtField>(&mut self, tag: u8, x: E) {
        let mut bytes = [0u8; 28];
        let coeffs = x.coeffs();
        for (i, &c) in coeffs.iter().enumerate() {
            bytes[4 * i..4 * i + 4].copy_from_slice(&c.0.to_le_bytes());
        }
        self.absorb_bytes(tag, &bytes[..E::DEG * 4]);
    }

    pub fn squeeze_bytes32(&mut self) -> [u8; 32] {
        let mut block = [0u8; 64];
        block[0..32].copy_from_slice(&self.state);
        block[32] = 0x01; // Distinct domain tag for squeeze (vs 0x02 for PoW)
        block[33..41].copy_from_slice(&self.counter.to_le_bytes());
        block[41] = 0x80;
        block[62] = 0x01;
        block[63] = 0x48; // 41 bytes = 328 bits = 0x0148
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
        self.challenge_ext()
    }

    /// Squeeze a uniform `E: ExtField` challenge element via unbiased rejection sampling.
    pub fn challenge_ext<E: ExtField>(&mut self) -> E {
        let mut c = [Fp::ZERO; 7];
        for lane in c.iter_mut().take(E::DEG) {
            *lane = self.challenge_fp();
        }
        E::from_coeffs(&c[..E::DEG])
    }

    /// Squeeze a uniform nonzero `Fp5` challenge element (`∈ F_{p^5} \ {0}`).
    pub fn challenge_fp5_nonzero(&mut self) -> Fp5 {
        self.challenge_ext_nonzero()
    }

    /// Squeeze a uniform nonzero `E: ExtField` challenge element (`∈ E \ {0}`).
    pub fn challenge_ext_nonzero<E: ExtField>(&mut self) -> E {
        loop {
            let v = self.challenge_ext::<E>();
            if v != E::ZERO {
                return v;
            }
        }
    }

    /// Squeeze a uniform `Fp5` challenge element strictly excluding `Fp5::ONE`.
    pub fn challenge_fp5_not_one(&mut self) -> Fp5 {
        self.challenge_ext_not_one()
    }

    /// Squeeze a uniform `E: ExtField` challenge element strictly excluding `E::ONE`.
    pub fn challenge_ext_not_one<E: ExtField>(&mut self) -> E {
        loop {
            let v = self.challenge_ext::<E>();
            if v != E::ONE {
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

    /// Squeeze `count` unbiased uniform query indices in `0 .. num_leaves`!
    /// When `num_leaves` is a power of 2, bit-exact identical to `challenge_indices`;
    /// otherwise uses zero-bias rejection sampling over `0 .. num_leaves.next_power_of_two()`.
    pub fn challenge_indices_mod(&mut self, count: usize, num_leaves: usize) -> Vec<usize> {
        assert!((1..=(1usize << 31)).contains(&num_leaves));
        if num_leaves.is_power_of_two() {
            return self.challenge_indices(count, num_leaves.trailing_zeros());
        }
        let mask = (num_leaves.next_power_of_two() as u32) - 1;
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            let b = self.squeeze_bytes32();
            for ch in b.chunks_exact(4) {
                if out.len() == count {
                    break;
                }
                let cand = (u32::from_le_bytes(ch.try_into().unwrap()) & mask) as usize;
                if cand < num_leaves {
                    out.push(cand);
                }
            }
        }
        out
    }

    /// Check if `nonce` satisfies `pow_bits` leading zero bits on
    /// `SHA256_compress(state || 0x02 || counter_le || nonce_le)` (strictly domain-separated from
    /// `squeeze_bytes32` which uses domain tag `0x01`, and bound to `self.counter`).
    #[inline]
    pub fn check_pow_raw(state: &[u8; 32], counter: u64, nonce: u64, pow_bits: u32) -> bool {
        if pow_bits == 0 {
            return true;
        }
        if pow_bits > 64 {
            return false;
        }
        let mut block = [0u8; 64];
        block[0..32].copy_from_slice(state);
        block[32] = 0x02; // Distinct domain tag for PoW (vs 0x01 for squeeze)
        block[33..41].copy_from_slice(&counter.to_le_bytes());
        block[41..49].copy_from_slice(&nonce.to_le_bytes());
        block[49] = 0x80;
        block[62] = 0x01;
        block[63] = 0x88; // 49 bytes = 392 bits = 0x0188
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
        assert!(pow_bits <= 64, "pow_bits must be <= 64");
        let state = self.state;
        let counter = self.counter;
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
                    block[32] = 0x02;
                    block[33..41].copy_from_slice(&counter.to_le_bytes());
                    block[49] = 0x80;
                    block[62] = 0x01;
                    block[63] = 0x88;

                    loop {
                        // Batch 4096 checks between atomic flag loads for maximum M5 Pro pipeline throughput!
                        for _ in 0..4096 {
                            block[41..49].copy_from_slice(&nonce.to_le_bytes());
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
        debug_assert!(Self::check_pow_raw(&state, counter, nonce, pow_bits));
        self.absorb_bytes(0xEE, &nonce.to_le_bytes());
        nonce
    }

    /// Independent verifier PoW check (1 single hardware SHA-256 compression!).
    pub fn verify_pow(&mut self, nonce: u64, pow_bits: u32) -> Result<(), &'static str> {
        if !Self::check_pow_raw(&self.state, self.counter, nonce, pow_bits) {
            return Err("transcript: invalid PoW nonce");
        }
        self.absorb_bytes(0xEE, &nonce.to_le_bytes());
        Ok(())
    }

    // ========================================================================
    // 144-Bit State-Salted Single-Block `SKS-FS` / `μSKS-FS` + Nested PoW!
    // ========================================================================
    // Step payload: `(0x10 + branch) [1B] || state[0..18] [18B = 144b salt] || step_u32_le [4B] || y [32B]`
    // Total = 55 B <= 55 B -> EXACTLY ONE FIPS 180-4 SHA-256 compression block (zero extra blocks,
    // 100% compatible with standard `hashlib.sha256` AND certified by `state_salted_sks_single_block`!).
    // PoW is STRICTLY NESTED inside `y_final` (defeating Protocol 2A VTAA breaks!).

    /// Exact continuous threshold PoW predicate (`Pr[pass] = floor(2^64 / p_pow) / 2^64 <= 1 / p_pow`).
    /// For power-of-2 `p_pow = 2^b`, bit-exact identical to `leading_zeros >= b`!
    #[inline]
    pub fn check_pow_threshold(digest: &[u8; 32], p_pow: u64) -> bool {
        if p_pow <= 1 {
            return true;
        }
        let hi64 = u64::from_be_bytes(digest[0..8].try_into().unwrap());
        let thresh = ((1u128 << 64) / (p_pow as u128)) as u64;
        hi64 < thresh
    }

    /// Maximum permitted per-branch SKS-FS chain length (`2^31`), preventing both `u32` step
    /// wrap-around (`step_u32_le`) and verifier CPU-exhaustion DoS from crafted claims.
    pub const MAX_SKS_STEPS: u64 = 1u64 << 31;

    /// Evaluate ONE 144-bit state-salted single-block SHA-256 sequential chain of exact total depth
    /// `t_branch >= 1` (1 init compression + `t_branch - 1` 55-byte step compressions!).
    #[inline]
    pub fn sks_eval_branch(
        state: &[u8; 32],
        counter: u64,
        branch: u32,
        nonce: u64,
        t_branch: u64,
    ) -> [u8; 32] {
        assert!(
            branch < 64 && (1..=Self::MAX_SKS_STEPS).contains(&t_branch),
            "sks_eval_branch: invalid branch ({}) or t_branch ({})",
            branch,
            t_branch
        );
        // Init compression (53 bytes = 424 bits = 0x01A8):
        // `state[0..32] || 0x03 || counter_le[8] || branch_u32_le[4] || nonce_u64_le[8]`
        let mut init_blk = [0u8; 64];
        init_blk[0..32].copy_from_slice(state);
        init_blk[32] = 0x03;
        init_blk[33..41].copy_from_slice(&counter.to_le_bytes());
        init_blk[41..45].copy_from_slice(&branch.to_le_bytes());
        init_blk[45..53].copy_from_slice(&nonce.to_le_bytes());
        init_blk[53] = 0x80;
        init_blk[62] = 0x01;
        init_blk[63] = 0xA8; // 53 * 8 = 424 bits
        let mut st = SHA256_IV;
        sha256_compress_fast(&mut st, &init_blk);

        if t_branch > 1 {
            // Single-block 55-byte step loop (55 * 8 = 440 bits = 0x01B8):
            // `(0x10 + branch)[1B] || state[0..18][18B] || step_u32_le[4B] || y_step[32B]`
            let mut step_blk = [0u8; 64];
            step_blk[0] = 0x10u8 + (branch as u8);
            step_blk[1..19].copy_from_slice(&state[0..18]);
            step_blk[55] = 0x80;
            step_blk[62] = 0x01;
            step_blk[63] = 0xB8;
            let steps = (t_branch - 1) as u32;
            for step in 0..steps {
                step_blk[19..23].copy_from_slice(&step.to_le_bytes());
                for i in 0..8 {
                    step_blk[23 + 4 * i..27 + 4 * i].copy_from_slice(&st[i].to_be_bytes());
                }
                st = SHA256_IV;
                sha256_compress_fast(&mut st, &step_blk);
            }
        }

        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
        }
        out
    }

    /// Evaluate `k_branches` domain-separated 144-bit state-salted `SKS-FS` chains totaling `>= t_eff`
    /// hashes (`t_branch = ceil(t_eff / k_branches)`) and combine their endpoints cleanly!
    pub fn sks_eval_all(
        state: &[u8; 32],
        counter: u64,
        nonce: u64,
        t_eff: u64,
        k_branches: u32,
    ) -> [u8; 32] {
        assert!((1..=64).contains(&k_branches), "k_branches must be in 1..=64");
        let t_eff = t_eff.max(1);
        let k64 = k_branches as u64;
        let t_branch = (t_eff + k64 - 1) / k64;
        if k_branches == 1 {
            return Self::sks_eval_branch(state, counter, 0, nonce, t_branch);
        }

        let k_usize = k_branches as usize;
        let mut branch_outs = vec![[0u8; 32]; k_usize];
        if t_branch >= 2048 {
            thread::scope(|s| {
                for (b, slot) in branch_outs.iter_mut().enumerate() {
                    s.spawn(move || {
                        *slot = Self::sks_eval_branch(state, counter, b as u32, nonce, t_branch);
                    });
                }
            });
        } else {
            for (b, slot) in branch_outs.iter_mut().enumerate() {
                *slot = Self::sks_eval_branch(state, counter, b as u32, nonce, t_branch);
            }
        }

        // Domain-separated combiner (`0x05`): length = 61 + 32*K >= 125 B
        let mut comb = Vec::with_capacity(61 + 32 * k_usize);
        comb.push(0x05);
        comb.extend_from_slice(state);
        comb.extend_from_slice(&counter.to_le_bytes());
        comb.extend_from_slice(&nonce.to_le_bytes());
        comb.extend_from_slice(&k_branches.to_le_bytes());
        comb.extend_from_slice(&t_branch.to_le_bytes());
        for y in &branch_outs {
            comb.extend_from_slice(y);
        }
        sha256(&comb)
    }

    /// Stretch-only `μSKS-FS` / `SKS-FS` (`nonce = 0`, `p_pow = 1`) before squeezing a challenge!
    /// Zero-cost no-op whenever `t_eff <= 1`.
    pub fn sks_stretch(&mut self, t_eff: u64, k_branches: u32) {
        if t_eff <= 1 {
            return;
        }
        let y = Self::sks_eval_all(&self.state, self.counter, 0, t_eff, k_branches);
        let mut payload = [0u8; 40];
        payload[8..40].copy_from_slice(&y);
        self.absorb_bytes(0xEF, &payload);
    }

    /// Prover: grind a `nonce` whose **nested** 144-bit state-salted `SKS-FS` output `y_final`
    /// satisfies continuous PoW threshold `hi64(y_final) < floor(2^64 / p_pow)`, then absorb `(nonce, y_final)`!
    pub fn sks_grind_pow(&mut self, t_eff: u64, k_branches: u32, p_pow: u64) -> u64 {
        if t_eff <= 1 && p_pow <= 1 {
            let payload = [0u8; 40];
            self.absorb_bytes(0xEF, &payload);
            return 0;
        }
        let state = self.state;
        let counter = self.counter;

        let (win_nonce, win_y) = if p_pow <= 1 {
            let y = Self::sks_eval_all(&state, counter, 0, t_eff, k_branches);
            (0u64, y)
        } else if k_branches == 1 {
            // Parallelize across candidate nonces across all hardware cores!
            let found = AtomicBool::new(false);
            let winner = AtomicU64::new(0);
            let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
            let t_branch = t_eff.max(1);
            let batch = if t_branch <= 16 { 1024 } else { 1 };
            thread::scope(|s| {
                for tid in 0..n_threads {
                    let found_ref = &found;
                    let winner_ref = &winner;
                    s.spawn(move || {
                        let mut nonce = tid as u64;
                        let stride = n_threads as u64;
                        loop {
                            for _ in 0..batch {
                                let y = Self::sks_eval_branch(&state, counter, 0, nonce, t_branch);
                                if Self::check_pow_threshold(&y, p_pow) {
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
            let n = winner.load(Ordering::Relaxed);
            let y = Self::sks_eval_branch(&state, counter, 0, n, t_branch);
            (n, y)
        } else {
            // Multi-branch `K > 1`: each candidate nonce parallelizes across all `K` branches!
            let mut nonce = 0u64;
            loop {
                let y = Self::sks_eval_all(&state, counter, nonce, t_eff, k_branches);
                if Self::check_pow_threshold(&y, p_pow) {
                    break (nonce, y);
                }
                nonce += 1;
            }
        };

        debug_assert!(Self::check_pow_threshold(&win_y, p_pow));
        let mut payload = [0u8; 40];
        payload[0..8].copy_from_slice(&win_nonce.to_le_bytes());
        payload[8..40].copy_from_slice(&win_y);
        self.absorb_bytes(0xEF, &payload);
        win_nonce
    }

    /// Independent verifier: recompute nested 144-bit state-salted `SKS-FS` (`t_eff`, `k_branches`)
    /// for `nonce`, verify continuous PoW threshold `p_pow`, and absorb `(nonce, y_final)`!
    pub fn sks_verify_pow(
        &mut self,
        nonce: u64,
        t_eff: u64,
        k_branches: u32,
        p_pow: u64,
    ) -> Result<usize, &'static str> {
        if t_eff <= 1 && p_pow <= 1 {
            if nonce != 0 {
                return Err("transcript: nonzero nonce when SKS-FS/PoW disabled");
            }
            let payload = [0u8; 40];
            self.absorb_bytes(0xEF, &payload);
            return Ok(0);
        }
        if !(1..=64).contains(&k_branches) {
            return Err("transcript: k_branches must be in 1..=64");
        }
        let k64 = k_branches as u64;
        let t_branch = (t_eff.max(1).saturating_add(k64 - 1)) / k64;
        if t_branch > Self::MAX_SKS_STEPS {
            return Err("transcript: SKS-FS t_branch exceeds MAX_SKS_STEPS");
        }
        let y = Self::sks_eval_all(&self.state, self.counter, nonce, t_eff, k_branches);
        if !Self::check_pow_threshold(&y, p_pow) {
            return Err("transcript: invalid SKS-FS PoW nonce");
        }
        let mut payload = [0u8; 40];
        payload[0..8].copy_from_slice(&nonce.to_le_bytes());
        payload[8..40].copy_from_slice(&y);
        self.absorb_bytes(0xEF, &payload);
        Ok((t_branch * k64) as usize)
    }
}
