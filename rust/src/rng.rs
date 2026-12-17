//! Zero-Dependency Cryptographically Secure PRNG seeded from OS entropy
//! (`/dev/urandom` on Unix/macOS, `BCryptGenRandom` on Windows) + volatile secret zeroization!
//!
//! Uses 256 bits of fresh OS entropy per prover invocation to key a hardware-accelerated
//! SHA-256 CTR-DRBG, generating unbiased KoalaBear `Fp` and `Fp5` blinding values, and
//! wipes all key/buffer material via `write_volatile` + `SeqCst` fence on `Drop`.

use crate::koala::{ExtField, Fp, Fp5, KOALA_P};
use crate::sha_hw::sha256_compress_fast;
use std::ptr::write_volatile;
use std::sync::atomic::{compiler_fence, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// Securely wipe a byte slice using volatile writes + a compiler memory barrier so the
/// optimizer cannot elide dead-store zeroization of private seeds or keys.
#[inline(never)]
pub fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        unsafe { write_volatile(b, 0u8) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Securely wipe a slice of KoalaBear `Fp` witness/polynomial elements using volatile writes.
#[inline(never)]
pub fn zeroize_fp(buf: &mut [Fp]) {
    for x in buf.iter_mut() {
        unsafe { write_volatile(&mut x.0, 0u32) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Securely wipe a slice of KoalaBear `Fp5` elements (CFS17 masks / folded polynomials) using volatile writes.
#[inline(never)]
pub fn zeroize_fp5(buf: &mut [Fp5]) {
    zeroize_ext(buf);
}

/// Securely wipe a slice of any KoalaBear `ExtField` elements (`Fp5`/`Fp6`/`Fp7`) using volatile writes.
#[inline(never)]
pub fn zeroize_ext<E: ExtField>(buf: &mut [E]) {
    for x in buf.iter_mut() {
        for lane in x.coeffs_mut().iter_mut() {
            unsafe { write_volatile(&mut lane.0, 0u32) };
        }
    }
    compiler_fence(Ordering::SeqCst);
}

/// Securely wipe a `u64` limb buffer (`U256` private keys / scalars) using volatile writes.
#[inline(never)]
pub fn zeroize_u64(buf: &mut [u64]) {
    for x in buf.iter_mut() {
        unsafe { write_volatile(x, 0u64) };
    }
    compiler_fence(Ordering::SeqCst);
}

#[cfg(not(windows))]
fn fill_os_entropy(dst: &mut [u8; 32]) {
    use std::fs::File;
    use std::io::Read;
    let mut f = File::open("/dev/urandom")
        .expect("OS CSPRNG (/dev/urandom) is required for zero-knowledge blinding");
    f.read_exact(dst)
        .expect("failed to read 32 bytes from /dev/urandom");
}

#[cfg(windows)]
fn fill_os_entropy(dst: &mut [u8; 32]) {
    #[link(name = "bcrypt")]
    extern "system" {
        fn BCryptGenRandom(
            hAlgorithm: *mut core::ffi::c_void,
            pbBuffer: *mut u8,
            cbBuffer: u32,
            dwFlags: u32,
        ) -> i32;
    }
    const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;
    let status = unsafe {
        BCryptGenRandom(
            core::ptr::null_mut(),
            dst.as_mut_ptr(),
            dst.len() as u32,
            BCRYPT_USE_SYSTEM_PREFERRED_RNG,
        )
    };
    assert_eq!(status, 0, "BCryptGenRandom failed with NTSTATUS {}", status);
}

pub struct ZkRng {
    key: [u8; 32],
    counter: u64,
    buf: [u8; 32],
    pos: usize,
}

impl Drop for ZkRng {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.key);
        zeroize_bytes(&mut self.buf);
        unsafe { write_volatile(&mut self.counter, 0u64) };
        compiler_fence(Ordering::SeqCst);
    }
}

impl ZkRng {
    /// Seed a fresh CSPRNG from 32 bytes of OS entropy.
    pub fn from_os_entropy() -> Self {
        let mut key = [0u8; 32];
        fill_os_entropy(&mut key);
        // Mix high-resolution wall-clock nonce as defense-in-depth (never replaces OS entropy!)
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        for (i, b) in nanos.to_le_bytes().iter().enumerate() {
            key[i] ^= b;
        }
        Self {
            key,
            counter: 0,
            buf: [0u8; 32],
            pos: 32,
        }
    }

    /// Derive an independent child stream (for multi-threaded blinding fill).
    pub fn split_child(&mut self, stream_id: u64) -> Self {
        let mut child_key = [0u8; 32];
        for i in 0..32 {
            child_key[i] = self.next_byte();
        }
        for (i, b) in stream_id.to_le_bytes().iter().enumerate() {
            child_key[i] ^= b;
        }
        Self {
            key: child_key,
            counter: 0,
            buf: [0u8; 32],
            pos: 32,
        }
    }

    #[inline]
    fn refill(&mut self) {
        let mut block = [0u8; 64];
        block[0..32].copy_from_slice(&self.key);
        block[32..40].copy_from_slice(&self.counter.to_le_bytes());
        block[40] = 0x80;
        block[62] = 0x01;
        block[63] = 0x40; // 40 bytes = 320 bits
        let mut st = SHA256_IV;
        sha256_compress_fast(&mut st, &block);
        for i in 0..8 {
            self.buf[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
        }
        self.counter = self.counter.wrapping_add(1);
        self.pos = 0;
    }

    #[inline]
    fn next_byte(&mut self) -> u8 {
        if self.pos >= 32 {
            self.refill();
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        b
    }

    #[inline]
    pub fn next_u32(&mut self) -> u32 {
        if self.pos + 4 > 32 {
            self.refill();
        }
        let v = u32::from_le_bytes(self.buf[self.pos..self.pos + 4].try_into().unwrap());
        self.pos += 4;
        v
    }

    /// Uniformly random KoalaBear `Fp` element via unbiased rejection sampling.
    #[inline]
    pub fn next_fp(&mut self) -> Fp {
        loop {
            let v = self.next_u32() & 0x7FFF_FFFF;
            if v < KOALA_P {
                return Fp(v);
            }
        }
    }

    /// Uniformly random KoalaBear `Fp5` element.
    #[inline]
    pub fn next_fp5(&mut self) -> Fp5 {
        self.next_ext()
    }

    /// Uniformly random KoalaBear `E: ExtField` element (`Fp5`/`Fp6`/`Fp7`).
    #[inline]
    pub fn next_ext<E: ExtField>(&mut self) -> E {
        let mut c = [Fp::ZERO; 7];
        for lane in c.iter_mut().take(E::DEG) {
            *lane = self.next_fp();
        }
        E::from_coeffs(&c[..E::DEG])
    }
}
