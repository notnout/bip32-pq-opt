//! KoalaBear prime field `F_p` (`p = 2^31 - 2^24 + 1 = 0x7f000001`),
//! irreducible quartic extension `F_{p^4} = F_p[X] / (X^4 - 3)`,
//! parallel 18-core radix-2 Cooley-Tukey NTT, bit-reversed coset folding,
//! and tight 31-bit / 124-bit field serialization!

use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::thread;

/// KoalaBear prime: `p = 2^31 - 2^24 + 1 = 2,130,706,433`.
pub const KOALA_P: u32 = 0x7f00_0001;
/// Primitive `2^24`-th root of unity in KoalaBear (`3^127 mod p`).
pub const KOALA_W24: u32 = 0x6ac4_9f88;
/// Quartic extension non-residue `W = 3` (`X^4 - 3` is irreducible over `F_p`).
pub const KOALA_W: u32 = 3;

/// Base field element in canonical representation `0 <= val < KOALA_P`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fp(pub u32);

impl Fp {
    pub const ZERO: Fp = Fp(0);
    pub const ONE: Fp = Fp(1);
    pub const TWO: Fp = Fp(2);
    pub const INV_TWO: Fp = Fp((KOALA_P + 1) / 2);

    #[inline]
    pub const fn new(v: u32) -> Self {
        Fp(if v >= KOALA_P { v % KOALA_P } else { v })
    }

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Fp((v % (KOALA_P as u64)) as u32)
    }

    #[inline]
    pub fn pow(self, mut exp: u64) -> Self {
        let mut res = Fp::ONE;
        let mut base = self;
        while exp > 0 {
            if exp & 1 == 1 {
                res *= base;
            }
            base *= base;
            exp >>= 1;
        }
        res
    }

    #[inline]
    pub fn inv(self) -> Self {
        debug_assert!(self.0 != 0);
        self.pow((KOALA_P - 2) as u64)
    }

    /// Primitive `2^log_n`-th root of unity (`log_n <= 24`).
    #[inline]
    pub fn two_adic_root(log_n: u32) -> Self {
        assert!(log_n <= 24);
        let mut w = Fp(KOALA_W24);
        for _ in log_n..24 {
            w *= w;
        }
        w
    }

    #[inline]
    pub fn mul_w(self) -> Self {
        // Multiply by W = 3 in F_p without division
        let d = self + self;
        d + self
    }
}

impl Add for Fp {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        let s = self.0 + rhs.0;
        Fp(if s >= KOALA_P { s - KOALA_P } else { s })
    }
}
impl AddAssign for Fp {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl Sub for Fp {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Fp(if self.0 >= rhs.0 { self.0 - rhs.0 } else { self.0 + KOALA_P - rhs.0 })
    }
}
impl SubAssign for Fp {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl Neg for Fp {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        if self.0 == 0 { Fp::ZERO } else { Fp(KOALA_P - self.0) }
    }
}
/// Barrett reciprocal `floor(2^64 / KOALA_P)` for exact division-free ARM64 `umulh` multiplication!
const KOALA_BARRETT_MU: u64 = ((1u128 << 64) / (KOALA_P as u128)) as u64;

impl Mul for Fp {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        // Exact division-free Barrett reduction: `prod < p^2 < 2^62`, `0 <= prod - q*p < 2*p`!
        let prod = (self.0 as u64) * (rhs.0 as u64);
        let q = (((prod as u128) * (KOALA_BARRETT_MU as u128)) >> 64) as u64;
        let mut r = (prod - q * (KOALA_P as u64)) as u32;
        if r >= KOALA_P {
            r -= KOALA_P;
        }
        Fp(r)
    }
}
impl MulAssign for Fp {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}

// ============================================================================
// Quartic Extension Field `F_{p^4} = F_p[X] / (X^4 - 3)` (~124-bit field!)
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fp4(pub [Fp; 4]);

impl Fp4 {
    pub const ZERO: Fp4 = Fp4([Fp::ZERO; 4]);
    pub const ONE: Fp4 = Fp4([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Fp4([x, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline]
    pub fn scale_fp(self, s: Fp) -> Self {
        Fp4([self.0[0] * s, self.0[1] * s, self.0[2] * s, self.0[3] * s])
    }

    #[inline]
    pub fn sq(self) -> Self {
        self * self
    }

    pub fn pow(self, mut exp: u64) -> Self {
        let mut res = Fp4::ONE;
        let mut base = self;
        while exp > 0 {
            if exp & 1 == 1 {
                res *= base;
            }
            base *= base;
            exp >>= 1;
        }
        res
    }

    /// Exact tower-norm inverse in `F_p[X]/(X^4 - 3)` using only 1 base-field inversion!
    /// Write `a = (a0 + a2 u) + X*(a1 + a3 u)` where `u = X^2, u^2 = 3`.
    pub fn inv(self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        // A = (a0, a2), B = (a1, a3) in F_{p^2} = F_p[u]/(u^2 - 3)
        // A^2 = (a0^2 + 3 a2^2, 2 a0 a2)
        let a_sq0 = a0 * a0 + (a2 * a2).mul_w();
        let a_sq1 = (a0 * a2) + (a0 * a2);
        // B^2 = (a1^2 + 3 a3^2, 2 a1 a3)
        let b_sq0 = a1 * a1 + (a3 * a3).mul_w();
        let b_sq1 = (a1 * a3) + (a1 * a3);
        // B^2 * u = (3 * b_sq1, b_sq0)
        // D = A^2 - B^2 * u = (d0, d1)
        let d0 = a_sq0 - b_sq1.mul_w();
        let d1 = a_sq1 - b_sq0;
        // Inv(D) in F_{p^2}: norm = d0^2 - 3 d1^2
        let norm_inv = (d0 * d0 - (d1 * d1).mul_w()).inv();
        let id0 = d0 * norm_inv;
        let id1 = (-d1) * norm_inv;
        // Result = (A - B X) * Inv(D)
        // Even part = A * Inv(D) = (a0*id0 + 3*a2*id1, a0*id1 + a2*id0)
        let r0 = a0 * id0 + (a2 * id1).mul_w();
        let r2 = a0 * id1 + a2 * id0;
        // Odd part = -B * Inv(D)
        let r1 = -(a1 * id0 + (a3 * id1).mul_w());
        let r3 = -(a1 * id1 + a3 * id0);
        Fp4([r0, r1, r2, r3])
    }
}

impl Add for Fp4 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Fp4([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
        ])
    }
}
impl AddAssign for Fp4 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl Sub for Fp4 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Fp4([
            self.0[0] - rhs.0[0],
            self.0[1] - rhs.0[1],
            self.0[2] - rhs.0[2],
            self.0[3] - rhs.0[3],
        ])
    }
}
impl SubAssign for Fp4 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl Neg for Fp4 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Fp4([-self.0[0], -self.0[1], -self.0[2], -self.0[3]])
    }
}
impl Mul for Fp4 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = rhs.0;
        let c0 = a0 * b0 + (a1 * b3 + a2 * b2 + a3 * b1).mul_w();
        let c1 = a0 * b1 + a1 * b0 + (a2 * b3 + a3 * b2).mul_w();
        let c2 = a0 * b2 + a1 * b1 + a2 * b0 + (a3 * b3).mul_w();
        let c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0;
        Fp4([c0, c1, c2, c3])
    }
}
impl MulAssign for Fp4 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}

// ============================================================================
// Tight 31-bit Bit-Packing for KoalaBear `Fp` and `Fp4` (saves 3.125% proof bytes!)
// ============================================================================

pub fn pack_fp_slice(elems: &[Fp], out: &mut Vec<u8>) {
    let mut acc: u64 = 0;
    let mut bits: u32 = 0;
    for &e in elems {
        acc |= (e.0 as u64) << bits;
        bits += 31;
        while bits >= 8 {
            out.push((acc & 0xFF) as u8);
            acc >>= 8;
            bits -= 8;
        }
    }
    if bits > 0 {
        out.push((acc & 0xFF) as u8);
    }
}

pub fn unpack_fp_slice(data: &[u8], count: usize) -> Option<(Vec<Fp>, usize)> {
    let need_bytes = (count * 31 + 7) / 8;
    if data.len() < need_bytes {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut acc: u64 = 0;
    let mut bits: u32 = 0;
    let mut pos = 0usize;
    for _ in 0..count {
        while bits < 31 {
            acc |= (data[pos] as u64) << bits;
            pos += 1;
            bits += 8;
        }
        let v = (acc & 0x7FFF_FFFF) as u32;
        if v >= KOALA_P {
            return None; // canonical range check!
        }
        out.push(Fp(v));
        acc >>= 31;
        bits -= 31;
    }
    // Check unused padding bits are zero (prevents proof malleability!)
    if acc != 0 {
        return None;
    }
    Some((out, need_bytes))
}

pub fn pack_fp4_slice(elems: &[Fp4], out: &mut Vec<u8>) {
    let mut flat = Vec::with_capacity(elems.len() * 4);
    for e in elems {
        flat.extend_from_slice(&e.0);
    }
    pack_fp_slice(&flat, out);
}

pub fn unpack_fp4_slice(data: &[u8], count: usize) -> Option<(Vec<Fp4>, usize)> {
    let (flat, consumed) = unpack_fp_slice(data, count * 4)?;
    let mut out = Vec::with_capacity(count);
    for ch in flat.chunks_exact(4) {
        out.push(Fp4([ch[0], ch[1], ch[2], ch[3]]));
    }
    Some((out, consumed))
}

// ============================================================================
// Parallel 18-Core Bit-Reversed-Output Radix-2 NTT (DIF -> output in bit-reversed order!)
// ============================================================================
// WHY DIF (Decimation-in-Frequency) without final bit-reversal?
// Because WHIR wants Reed-Solomon evaluations in **BIT-REVERSED ORDER**!
// In bit-reversed order of domain `L = <w>` of size `N = 2^n`:
// - Element at index `idx` is `f(w^(bit_reverse(idx, n)))`!
// - Contiguous chunks of size `2^k` are EXACT cosets under `x -> x^(2^k)`!
// - Adjacent pairs `(2t, 2t+1)` are ALWAYS `(x, -x)` at every folding depth `0..k`!
// That means ZERO bit-reversal permutation cost for the prover AND zero index shuffling!

#[inline]
pub fn bit_reverse(x: usize, bits: u32) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS - bits)
    }
}

/// Cache-local recursive/iterative DIF NTT on a single independent block of size `blk.len()`.
/// Splits recursively down to L1-cache-resident size (`<= 4096` elems = 16 KB) so the last 12 stages
/// run 100% inside L1 cache with ZERO DRAM round-trips!
fn ntt_dif_fp_local(blk: &mut [Fp], twiddles: &[Fp], step: usize) {
    let len = blk.len();
    if len <= 4096 {
        let mut half = len / 2;
        let mut cur_step = step;
        while half >= 1 {
            let sub_len = half * 2;
            for sub in blk.chunks_exact_mut(sub_len) {
                let (lo, hi) = sub.split_at_mut(half);
                for j in 0..half {
                    let u = lo[j];
                    let v = hi[j];
                    lo[j] = u + v;
                    hi[j] = (u - v) * twiddles[j * cur_step];
                }
            }
            half >>= 1;
            cur_step <<= 1;
        }
        return;
    }
    let half = len / 2;
    let (lo, hi) = blk.split_at_mut(half);
    for j in 0..half {
        let u = lo[j];
        let v = hi[j];
        lo[j] = u + v;
        hi[j] = (u - v) * twiddles[j * step];
    }
    ntt_dif_fp_local(lo, twiddles, step << 1);
    ntt_dif_fp_local(hi, twiddles, step << 1);
}

/// Internal DIF radix-2 NTT over `Fp` using precomputed twiddles of length `buf.len() / 2`.
/// Parallelizes top global stages across 18 cores, then switches ONCE to L1-cache-fused local NTTs!
fn ntt_dif_fp_bitrev_with_twiddles(buf: &mut [Fp], twiddles: &[Fp]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }

    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if n < 32768 {
        ntt_dif_fp_local(buf, twiddles, 1);
        return;
    }

    let mut half = n / 2;
    let mut step = 1usize;
    while half >= 1 {
        let block_len = half * 2;
        let num_blocks = n / block_len;
        if num_blocks >= n_threads {
            // All remaining stages are 100% independent per block -> ONE scope, L1-cache-fused!
            let blocks_per_thread = (num_blocks + n_threads - 1) / n_threads;
            let elems_per_thread = blocks_per_thread * block_len;
            thread::scope(|s| {
                for chunk in buf.chunks_mut(elems_per_thread) {
                    s.spawn(move || {
                        for blk in chunk.chunks_exact_mut(block_len) {
                            ntt_dif_fp_local(blk, twiddles, step);
                        }
                    });
                }
            });
            return;
        }
        // Global early stages (`num_blocks < n_threads`): parallelize inside each block!
        for blk in buf.chunks_exact_mut(block_len) {
            let (lo, hi) = blk.split_at_mut(half);
            let chunk_sz = (half + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for (t_idx, (lc, hc)) in lo
                    .chunks_mut(chunk_sz)
                    .zip(hi.chunks_mut(chunk_sz))
                    .enumerate()
                {
                    let base_j = t_idx * chunk_sz;
                    s.spawn(move || {
                        for (off, (a, b)) in lc.iter_mut().zip(hc.iter_mut()).enumerate() {
                            let u = *a;
                            let v = *b;
                            *a = u + v;
                            *b = (u - v) * twiddles[(base_j + off) * step];
                        }
                    });
                }
            });
        }
        half >>= 1;
        step <<= 1;
    }
}

/// Parallel DIF Radix-2 NTT over `Fp`: takes coefficient vector `coeffs` (zero-padded to `N = 2^log_n`)
/// and outputs `evals_br[idx] = f(w^(bit_reverse(idx, log_n)))` in place!
pub fn ntt_dif_fp_bitrev(buf: &mut [Fp]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }
    let w_n = Fp::two_adic_root(log_n);
    let mut twiddles = Vec::with_capacity(n / 2);
    let mut cur = Fp::ONE;
    for _ in 0..(n / 2) {
        twiddles.push(cur);
        cur *= w_n;
    }
    ntt_dif_fp_bitrev_with_twiddles(buf, &twiddles);
}

/// Multi-Coset KoalaBear Bit-Reversed NTT over `Fp` supporting domains up to `2^30` (`64` disjoint
/// cosets `3^c * H_24` in pure 31-bit `F_p`, since `|F_p^*| / 2^24 = 127` is odd and `gcd(2^k, 127) = 1`)!
pub fn ntt_dif_fp_multicoset(coeffs: &[Fp], domain_log2: u32) -> Vec<Fp> {
    assert!(coeffs.len() <= (1usize << domain_log2));
    if domain_log2 <= 24 {
        let mut buf = vec![Fp::ZERO; 1usize << domain_log2];
        buf[..coeffs.len()].copy_from_slice(coeffs);
        ntt_dif_fp_bitrev(&mut buf);
        return buf;
    }
    let coset_bits = domain_log2 - 24;
    assert!(coset_bits <= 6, "max 64 disjoint cosets in KoalaBear (order 127)");
    let num_cosets = 1usize << coset_bits;
    let sub_len = 1usize << 24;
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    // Precompute H_24 twiddles ONCE and reuse across all `2^coset_bits` cosets!
    let w24 = Fp::two_adic_root(24);
    let mut twiddles = Vec::with_capacity(sub_len / 2);
    let mut cur = Fp::ONE;
    for _ in 0..(sub_len / 2) {
        twiddles.push(cur);
        cur *= w24;
    }

    let mut out = vec![Fp::ZERO; num_cosets * sub_len];
    for c in 0..num_cosets {
        let dst = &mut out[c * sub_len..(c + 1) * sub_len];
        if c == 0 {
            dst[..coeffs.len()].copy_from_slice(coeffs);
        } else {
            let alpha = Fp(KOALA_W).pow(c as u64);
            let chunk = (coeffs.len() + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for (t, (d_ch, c_ch)) in dst[..coeffs.len()]
                    .chunks_mut(chunk)
                    .zip(coeffs.chunks(chunk))
                    .enumerate()
                {
                    let start = (t * chunk) as u64;
                    s.spawn(move || {
                        let mut a_pow = alpha.pow(start);
                        for (d, &cv) in d_ch.iter_mut().zip(c_ch.iter()) {
                            *d = cv * a_pow;
                            a_pow *= alpha;
                        }
                    });
                }
            });
        }
        ntt_dif_fp_bitrev_with_twiddles(dst, &twiddles);
    }
    out
}

/// Cache-local recursive/iterative DIF NTT over `Fp4` (`<= 1024` elems = 16 KB L1 cache!).
fn ntt_dif_fp4_local(blk: &mut [Fp4], twiddles: &[Fp], step: usize) {
    let len = blk.len();
    if len <= 1024 {
        let mut half = len / 2;
        let mut cur_step = step;
        while half >= 1 {
            let sub_len = half * 2;
            for sub in blk.chunks_exact_mut(sub_len) {
                let (lo, hi) = sub.split_at_mut(half);
                for j in 0..half {
                    let u = lo[j];
                    let v = hi[j];
                    lo[j] = u + v;
                    hi[j] = (u - v).scale_fp(twiddles[j * cur_step]);
                }
            }
            half >>= 1;
            cur_step <<= 1;
        }
        return;
    }
    let half = len / 2;
    let (lo, hi) = blk.split_at_mut(half);
    for j in 0..half {
        let u = lo[j];
        let v = hi[j];
        lo[j] = u + v;
        hi[j] = (u - v).scale_fp(twiddles[j * step]);
    }
    ntt_dif_fp4_local(lo, twiddles, step << 1);
    ntt_dif_fp4_local(hi, twiddles, step << 1);
}

fn ntt_dif_fp4_bitrev_with_twiddles(buf: &mut [Fp4], twiddles: &[Fp]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }

    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if n < 16384 {
        ntt_dif_fp4_local(buf, twiddles, 1);
        return;
    }

    let mut half = n / 2;
    let mut step = 1usize;
    while half >= 1 {
        let block_len = half * 2;
        let num_blocks = n / block_len;
        if num_blocks >= n_threads {
            let blocks_per_thread = (num_blocks + n_threads - 1) / n_threads;
            let elems_per_thread = blocks_per_thread * block_len;
            thread::scope(|s| {
                for chunk in buf.chunks_mut(elems_per_thread) {
                    s.spawn(move || {
                        for blk in chunk.chunks_exact_mut(block_len) {
                            ntt_dif_fp4_local(blk, twiddles, step);
                        }
                    });
                }
            });
            return;
        }
        for blk in buf.chunks_exact_mut(block_len) {
            let (lo, hi) = blk.split_at_mut(half);
            let chunk_sz = (half + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for (t_idx, (lc, hc)) in lo
                    .chunks_mut(chunk_sz)
                    .zip(hi.chunks_mut(chunk_sz))
                    .enumerate()
                {
                    let base_j = t_idx * chunk_sz;
                    s.spawn(move || {
                        for (off, (a, b)) in lc.iter_mut().zip(hc.iter_mut()).enumerate() {
                            let u = *a;
                            let v = *b;
                            *a = u + v;
                            *b = (u - v).scale_fp(twiddles[(base_j + off) * step]);
                        }
                    });
                }
            });
        }
        half >>= 1;
        step <<= 1;
    }
}

/// Parallel DIF Radix-2 NTT over `Fp4`: outputs `evals_br[idx] = f(w^(bit_reverse(idx, log_n)))`!
pub fn ntt_dif_fp4_bitrev(buf: &mut [Fp4]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }
    let w_n = Fp::two_adic_root(log_n);
    let mut twiddles = Vec::with_capacity(n / 2);
    let mut cur = Fp::ONE;
    for _ in 0..(n / 2) {
        twiddles.push(cur);
        cur *= w_n;
    }
    ntt_dif_fp4_bitrev_with_twiddles(buf, &twiddles);
}

/// Multi-Coset KoalaBear Bit-Reversed NTT over `Fp4` (supports `domain_log2 <= 30`).
pub fn ntt_dif_fp4_multicoset(coeffs: &[Fp4], domain_log2: u32) -> Vec<Fp4> {
    assert!(coeffs.len() <= (1usize << domain_log2));
    if domain_log2 <= 24 {
        let mut buf = vec![Fp4::ZERO; 1usize << domain_log2];
        buf[..coeffs.len()].copy_from_slice(coeffs);
        ntt_dif_fp4_bitrev(&mut buf);
        return buf;
    }
    let coset_bits = domain_log2 - 24;
    assert!(coset_bits <= 6, "max 64 disjoint cosets in KoalaBear");
    let num_cosets = 1usize << coset_bits;
    let sub_len = 1usize << 24;
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);

    // Precompute H_24 twiddles ONCE and share across all cosets!
    let w24 = Fp::two_adic_root(24);
    let mut twiddles = Vec::with_capacity(sub_len / 2);
    let mut cur = Fp::ONE;
    for _ in 0..(sub_len / 2) {
        twiddles.push(cur);
        cur *= w24;
    }

    let mut out = vec![Fp4::ZERO; num_cosets * sub_len];
    for c in 0..num_cosets {
        let dst = &mut out[c * sub_len..(c + 1) * sub_len];
        if c == 0 {
            dst[..coeffs.len()].copy_from_slice(coeffs);
        } else {
            let alpha = Fp(KOALA_W).pow(c as u64);
            let chunk = (coeffs.len() + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for (t, (d_ch, c_ch)) in dst[..coeffs.len()]
                    .chunks_mut(chunk)
                    .zip(coeffs.chunks(chunk))
                    .enumerate()
                {
                    let start = (t * chunk) as u64;
                    s.spawn(move || {
                        let mut a_pow = alpha.pow(start);
                        for (d, &cv) in d_ch.iter_mut().zip(c_ch.iter()) {
                            *d = cv.scale_fp(a_pow);
                            a_pow *= alpha;
                        }
                    });
                }
            });
        }
        ntt_dif_fp4_bitrev_with_twiddles(dst, &twiddles);
    }
    out
}

/// Exact WHIR/FRI coset folding in bit-reversed order (single-coset `<= 2^24` AND multi-coset `2^25..2^30`)!
/// Given the `2^k` evaluations of `f` on coset `coset_idx` (located at bit-reversed indices
/// `[coset_idx * 2^k .. (coset_idx + 1) * 2^k]` in domain `L` of size `2^domain_log2`)
/// and folding challenges `alphas[0..k]` using sumcheck convention `c' = (1 - a)*c_even + a*c_odd`,
/// returns `(folded_eval, y_point)` where `y_point = x_0^(2^k)` and `folded_eval = f^{(k)}(y_point)`.
pub fn fold_bitrev_coset(
    coset_evals: &[Fp4],
    coset_idx: usize,
    domain_log2: u32,
    alphas: &[Fp4],
) -> (Fp4, Fp) {
    let k = alphas.len();
    assert_eq!(coset_evals.len(), 1usize << k);
    let (sub_log2, local_leaf, shift) = if domain_log2 <= 24 {
        (domain_log2, coset_idx, Fp::ONE)
    } else {
        let local_bits = 24 - (k as u32);
        let coset_c = coset_idx >> local_bits;
        let local_l = coset_idx & ((1usize << local_bits) - 1);
        (24u32, local_l, Fp(KOALA_W).pow(coset_c as u64))
    };
    let w_dom = Fp::two_adic_root(sub_log2);

    // Compute exact domain points `x = shift * w_dom^(bit_reverse(base + off))` for this coset
    let base_idx = local_leaf << k;
    let mut xs: Vec<Fp> = (0..(1usize << k))
        .map(|off| {
            let exp = bit_reverse(base_idx + off, sub_log2) as u64;
            shift * w_dom.pow(exp)
        })
        .collect();
    let mut vals = coset_evals.to_vec();

    // At each folding step `t`, adjacent pairs `(2*j, 2*j+1)` satisfy `xs[2*j+1] = -xs[2*j]`!
    for &alpha in alphas {
        let one_minus_a = Fp4::ONE - alpha;
        let half = vals.len() / 2;
        let mut next_vals = Vec::with_capacity(half);
        let mut next_xs = Vec::with_capacity(half);
        for j in 0..half {
            let f_pos = vals[2 * j];
            let f_neg = vals[2 * j + 1];
            let x = xs[2 * j];
            debug_assert_eq!(xs[2 * j + 1], -x, "bit-reversed pair must be (x, -x)!");
            let f_even = (f_pos + f_neg).scale_fp(Fp::INV_TWO);
            let f_odd = (f_pos - f_neg).scale_fp(Fp::INV_TWO * x.inv());
            next_vals.push(one_minus_a * f_even + alpha * f_odd);
            next_xs.push(x * x);
        }
        vals = next_vals;
        xs = next_xs;
    }
    debug_assert_eq!(vals.len(), 1);
    (vals[0], xs[0])
}
