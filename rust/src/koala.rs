//! KoalaBear prime field `F_p` (`p = 2^31 - 2^24 + 1 = 0x7f000001`),
//! zero-scalar-multiply irreducible extensions:
//! - `F_{p^5} = F_p[X] / (X^5 + X^2 - 1)` (~154.94-bit field)
//! - `F_{p^6} = F_p[X] / (X^6 + X^3 + 1)` (~185.93-bit field, zero-mul Frobenius `X^p = X^2`!)
//! - `F_{p^7} = F_p[X] / (X^7 + X^3 + X + 1)` (~216.92-bit field, strict QROM unbounded depth!)
//! plus generic `ExtField` trait, parallel 18-core ARM64 NEON Montgomery DIF NTT,
//! multi-coset `C <= 127` half-step `H_23`/`H_24` bit-reversed coset folding,
//! exact mixed-field tensor-algebra multiplication `E_pcs[X]/(f_gkr(X))`,
//! and tight 31-bit field serialization!

use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::thread;

/// KoalaBear prime: `p = 2^31 - 2^24 + 1 = 2,130,706,433`.
pub const KOALA_P: u32 = 0x7f00_0001;
/// Primitive `2^24`-th root of unity in KoalaBear (`3^127 mod p`).
pub const KOALA_W24: u32 = 0x6ac4_9f88;
/// Multiplicative coset generator `g = 3` (primitive root mod `KOALA_P`, coset order `127`).
pub const KOALA_W: u32 = 3;

/// Base field element in canonical representation `0 <= val < KOALA_P`.
#[repr(transparent)]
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
/// Montgomery constants for 4-wide ARM64 NEON SIMD butterflies:
/// `R = 2^32 mod KOALA_P = 0x01ff_fffe`, `MU = -KOALA_P^{-1} mod 2^32 = 0x7eff_ffff`!
pub const KOALA_R_MOD_P: u32 = 0x01ff_fffe;
pub const KOALA_MONT_MU: u32 = 0x7eff_ffff;

/// Exact division-free Barrett reduction for ANY `x: u64` (`0 <= x < 2^64`).
/// Satisfies `0 <= x - q * p < 2 * p`, so one conditional subtraction gives exact `x mod KOALA_P`.
#[inline]
fn barrett_reduce_u64(x: u64) -> Fp {
    let q = (((x as u128) * (KOALA_BARRETT_MU as u128)) >> 64) as u64;
    let mut r = (x - q * (KOALA_P as u64)) as u32;
    if r >= KOALA_P {
        r -= KOALA_P;
    }
    Fp(r)
}

impl Mul for Fp {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        barrett_reduce_u64((self.0 as u64) * (rhs.0 as u64))
    }
}
impl MulAssign for Fp {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}

// ============================================================================
// Quintic Extension Field `F_{p^5} = F_p[X] / (X^5 + X^2 - 1)` (~154.94-bit field!)
// ============================================================================
// Irreducibility of `f(X) = X^5 + X^2 - 1` over KoalaBear is formally verified
// via Rabin's criterion + explicit Bezout certificates!
// Reduction `X^5 == 1 - X^2` uses ZERO scalar multiplications (only 9 adds/subs)!

/// Precomputed Frobenius endomorphism rows `FROB1[i - 1] = (X^i)^p mod (X^5 + X^2 - 1)` for `i = 1..=4`.
const FROB1: [[u32; 5]; 4] = [
    [1576402667, 1173144480, 1567662457, 1206866823, 2428146],
    [1680345488, 1381986, 615237464, 1380104858, 295431824],
    [441230756, 323126830, 704986542, 1445620072, 503505220],
    [1364444097, 1144738982, 2008416047, 143367062, 1027410849],
];

/// Precomputed squared Frobenius rows `FROB2[i - 1] = (X^i)^(p^2) mod (X^5 + X^2 - 1)` for `i = 1..=4`.
const FROB2: [[u32; 5]; 4] = [
    [361322221, 1970254932, 446925412, 2022674657, 1632465862],
    [38642385, 43998532, 505661721, 64403975, 183375883],
    [606751683, 704817071, 1858809488, 1011252806, 1228083580],
    [29971245, 1609062143, 1047268670, 49952075, 774243406],
];

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fp5(pub [Fp; 5]);

impl Fp5 {
    pub const ZERO: Fp5 = Fp5([Fp::ZERO; 5]);
    pub const ONE: Fp5 = Fp5([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Fp5([x, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline]
    pub fn scale_fp(self, s: Fp) -> Self {
        Fp5([
            self.0[0] * s,
            self.0[1] * s,
            self.0[2] * s,
            self.0[3] * s,
            self.0[4] * s,
        ])
    }

    #[inline]
    pub fn sq(self) -> Self {
        self * self
    }

    /// Apply precomputed Frobenius linear map `a -> a^(p^k)` (`FROB1` for `k=1`, `FROB2` for `k=2`).
    #[inline]
    fn apply_frob(self, mat: &[[u32; 5]; 4]) -> Self {
        let a1 = self.0[1].0 as u64;
        let a2 = self.0[2].0 as u64;
        let a3 = self.0[3].0 as u64;
        let a4 = self.0[4].0 as u64;
        // 4 products < 4 * (p-1)^2 < u64::MAX -> single Barrett reduction per output coordinate!
        let c0 = self.0[0]
            + barrett_reduce_u64(
                a1 * (mat[0][0] as u64)
                    + a2 * (mat[1][0] as u64)
                    + a3 * (mat[2][0] as u64)
                    + a4 * (mat[3][0] as u64),
            );
        let c1 = barrett_reduce_u64(
            a1 * (mat[0][1] as u64)
                + a2 * (mat[1][1] as u64)
                + a3 * (mat[2][1] as u64)
                + a4 * (mat[3][1] as u64),
        );
        let c2 = barrett_reduce_u64(
            a1 * (mat[0][2] as u64)
                + a2 * (mat[1][2] as u64)
                + a3 * (mat[2][2] as u64)
                + a4 * (mat[3][2] as u64),
        );
        let c3 = barrett_reduce_u64(
            a1 * (mat[0][3] as u64)
                + a2 * (mat[1][3] as u64)
                + a3 * (mat[2][3] as u64)
                + a4 * (mat[3][3] as u64),
        );
        let c4 = barrett_reduce_u64(
            a1 * (mat[0][4] as u64)
                + a2 * (mat[1][4] as u64)
                + a3 * (mat[2][4] as u64)
                + a4 * (mat[3][4] as u64),
        );
        Fp5([c0, c1, c2, c3, c4])
    }

    /// Exact Frobenius-norm inversion in `F_p[X]/(X^5 + X^2 - 1)`:
    /// `conj = a^(p + p^2 + p^3 + p^4)`, `norm = a * conj ∈ F_p`, `a^{-1} = conj * norm^{-1}`!
    /// Uses ONLY 2 `Fp5` muls + 3 Frobenius linear maps + 1 base-field `Fp::inv`!
    pub fn inv(self) -> Self {
        debug_assert!(self != Fp5::ZERO);
        let a1 = self.apply_frob(&FROB1);
        let a2 = self.apply_frob(&FROB2);
        let a12 = a1 * a2; // a^(p + p^2)
        let a34 = a12.apply_frob(&FROB2); // a^(p^3 + p^4)
        let conj = a12 * a34; // a^(p + p^2 + p^3 + p^4)
        // Constant term `c0 = d0 + d5 - d8` of `self * conj` equals the exact norm in `F_p`!
        let d0 = self.0[0] * conj.0[0];
        let d5 = barrett_reduce_u64(
            (self.0[1].0 as u64) * (conj.0[4].0 as u64)
                + (self.0[2].0 as u64) * (conj.0[3].0 as u64)
                + (self.0[3].0 as u64) * (conj.0[2].0 as u64)
                + (self.0[4].0 as u64) * (conj.0[1].0 as u64),
        );
        let d8 = self.0[4] * conj.0[4];
        let norm = d0 + d5 - d8;
        let res = conj.scale_fp(norm.inv());
        debug_assert_eq!(self * res, Fp5::ONE);
        res
    }
}

impl Add for Fp5 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Fp5([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }
}
impl AddAssign for Fp5 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl Sub for Fp5 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Fp5([
            self.0[0] - rhs.0[0],
            self.0[1] - rhs.0[1],
            self.0[2] - rhs.0[2],
            self.0[3] - rhs.0[3],
            self.0[4] - rhs.0[4],
        ])
    }
}
impl SubAssign for Fp5 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl Neg for Fp5 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Fp5([-self.0[0], -self.0[1], -self.0[2], -self.0[3], -self.0[4]])
    }
}
impl Mul for Fp5 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a0 = self.0[0].0 as u64;
        let a1 = self.0[1].0 as u64;
        let a2 = self.0[2].0 as u64;
        let a3 = self.0[3].0 as u64;
        let a4 = self.0[4].0 as u64;
        let b0 = rhs.0[0].0 as u64;
        let b1 = rhs.0[1].0 as u64;
        let b2 = rhs.0[2].0 as u64;
        let b3 = rhs.0[3].0 as u64;
        let b4 = rhs.0[4].0 as u64;

        // Every sum of <= 4 products is `< 4 * (p-1)^2 < u64::MAX` -> ONLY 10 Barrett reductions!
        let d0 = barrett_reduce_u64(a0 * b0);
        let d1 = barrett_reduce_u64(a0 * b1 + a1 * b0);
        let d2 = barrett_reduce_u64(a0 * b2 + a1 * b1 + a2 * b0);
        let d3 = barrett_reduce_u64(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let d4_lo = barrett_reduce_u64(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1);
        let d4 = barrett_reduce_u64((d4_lo.0 as u64) + a4 * b0);
        let d5 = barrett_reduce_u64(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        let d6 = barrett_reduce_u64(a2 * b4 + a3 * b3 + a4 * b2);
        let d7 = barrett_reduce_u64(a3 * b4 + a4 * b3);
        let d8 = barrett_reduce_u64(a4 * b4);

        // Reduce mod `X^5 + X^2 - 1` (`X^5 = 1 - X^2`, `X^6 = X - X^3`, `X^7 = X^2 - X^4`, `X^8 = -1 + X^2 + X^3`):
        let c0 = d0 + d5 - d8;
        let c1 = d1 + d6;
        let c2 = d2 - d5 + d7 + d8;
        let c3 = d3 - d6 + d8;
        let c4 = d4 - d7;
        Fp5([c0, c1, c2, c3, c4])
    }
}
impl MulAssign for Fp5 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}

// ============================================================================
// Sextic Extension Field `F_{p^6} = F_p[X] / (X^6 + X^3 + 1)` (~185.93-bit field!)
// ============================================================================
// Zero-axiom Rabin irreducibility certified in `KoalaExtensions.lean::koala_f6_rabin_irreducible`.
// ZERO scalar multiplications in reduction (`X^6 = -X^3 - 1`, `X^9 = 1`) AND ZERO multiplications
// in Frobenius (`X^p == X^2` since `p = 2 (mod 9)`!).

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fp6(pub [Fp; 6]);

impl Fp6 {
    pub const ZERO: Fp6 = Fp6([Fp::ZERO; 6]);
    pub const ONE: Fp6 = Fp6([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Fp6([x, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline]
    pub fn scale_fp(self, s: Fp) -> Self {
        Fp6([
            self.0[0] * s,
            self.0[1] * s,
            self.0[2] * s,
            self.0[3] * s,
            self.0[4] * s,
            self.0[5] * s,
        ])
    }

    #[inline]
    pub fn sq(self) -> Self {
        self * self
    }

    /// Exact zero-multiply Frobenius endomorphism `a -> a^p` (`X^p == X^2 mod (X^6 + X^3 + 1)`).
    #[inline]
    pub fn frob(self) -> Self {
        Fp6([
            self.0[0] - self.0[3],
            self.0[5],
            self.0[1] - self.0[4],
            -self.0[3],
            self.0[2],
            -self.0[4],
        ])
    }

    /// Exact Frobenius-norm inversion in `F_p[X]/(X^6 + X^3 + 1)`:
    /// `conj = a^(p + p^2 + p^3 + p^4 + p^5)`, `norm = (a * conj)_0 ∈ F_p`, `a^{-1} = conj * norm^{-1}`!
    /// Uses ONLY 3 `Fp6` muls + zero-mul Frobenius + 1 base-field `Fp::inv`!
    pub fn inv(self) -> Self {
        debug_assert!(self != Fp6::ZERO);
        let a1 = self.frob();
        let a01 = self * a1; // a^(1 + p)
        let a23 = a01.frob().frob(); // a^(p^2 + p^3)
        let a45 = a23.frob().frob(); // a^(p^4 + p^5)
        let conj = a1 * (a23 * a45); // a^(p + p^2 + p^3 + p^4 + p^5)
        // Constant term `c0 = t0 + t9 - t6` of `self * conj` equals exact norm in `F_p`!
        let t0 = self.0[0] * conj.0[0];
        let t6_lo = barrett_reduce_u64(
            (self.0[1].0 as u64) * (conj.0[5].0 as u64)
                + (self.0[2].0 as u64) * (conj.0[4].0 as u64)
                + (self.0[3].0 as u64) * (conj.0[3].0 as u64)
                + (self.0[4].0 as u64) * (conj.0[2].0 as u64),
        );
        let t6 = barrett_reduce_u64((t6_lo.0 as u64) + (self.0[5].0 as u64) * (conj.0[1].0 as u64));
        let t9 = barrett_reduce_u64(
            (self.0[4].0 as u64) * (conj.0[5].0 as u64)
                + (self.0[5].0 as u64) * (conj.0[4].0 as u64),
        );
        let norm = t0 + t9 - t6;
        let res = conj.scale_fp(norm.inv());
        debug_assert_eq!(self * res, Fp6::ONE);
        res
    }
}

impl Add for Fp6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Fp6([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
            self.0[5] + rhs.0[5],
        ])
    }
}
impl AddAssign for Fp6 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl Sub for Fp6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Fp6([
            self.0[0] - rhs.0[0],
            self.0[1] - rhs.0[1],
            self.0[2] - rhs.0[2],
            self.0[3] - rhs.0[3],
            self.0[4] - rhs.0[4],
            self.0[5] - rhs.0[5],
        ])
    }
}
impl SubAssign for Fp6 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl Neg for Fp6 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Fp6([-self.0[0], -self.0[1], -self.0[2], -self.0[3], -self.0[4], -self.0[5]])
    }
}
impl Mul for Fp6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a0 = self.0[0].0 as u64;
        let a1 = self.0[1].0 as u64;
        let a2 = self.0[2].0 as u64;
        let a3 = self.0[3].0 as u64;
        let a4 = self.0[4].0 as u64;
        let a5 = self.0[5].0 as u64;
        let b0 = rhs.0[0].0 as u64;
        let b1 = rhs.0[1].0 as u64;
        let b2 = rhs.0[2].0 as u64;
        let b3 = rhs.0[3].0 as u64;
        let b4 = rhs.0[4].0 as u64;
        let b5 = rhs.0[5].0 as u64;

        let t0 = barrett_reduce_u64(a0 * b0);
        let t1 = barrett_reduce_u64(a0 * b1 + a1 * b0);
        let t2 = barrett_reduce_u64(a0 * b2 + a1 * b1 + a2 * b0);
        let t3 = barrett_reduce_u64(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let t4_lo = barrett_reduce_u64(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1);
        let t4 = barrett_reduce_u64((t4_lo.0 as u64) + a4 * b0);
        let t5_lo = barrett_reduce_u64(a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2);
        let t5 = barrett_reduce_u64((t5_lo.0 as u64) + a4 * b1 + a5 * b0);
        let t6_lo = barrett_reduce_u64(a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2);
        let t6 = barrett_reduce_u64((t6_lo.0 as u64) + a5 * b1);
        let t7 = barrett_reduce_u64(a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2);
        let t8 = barrett_reduce_u64(a3 * b5 + a4 * b4 + a5 * b3);
        let t9 = barrett_reduce_u64(a4 * b5 + a5 * b4);
        let t10 = barrett_reduce_u64(a5 * b5);

        // Reduce mod `X^6 + X^3 + 1` (`X^6 = -X^3-1`, `X^7 = -X^4-X`, `X^8 = -X^5-X^2`, `X^9 = 1`, `X^10 = X`):
        Fp6([
            t0 + t9 - t6,
            t1 + t10 - t7,
            t2 - t8,
            t3 - t6,
            t4 - t7,
            t5 - t8,
        ])
    }
}
impl MulAssign for Fp6 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}

// ============================================================================
// Septic Extension Field `F_{p^7} = F_p[X] / (X^7 + X^3 + X + 1)` (~216.92-bit field!)
// ============================================================================
// Zero-axiom Rabin irreducibility certified in `KoalaExtensions.lean::koala_f7_rabin_irreducible`.
// Minimal zero-scalar-multiply unit quadrinomial over KoalaBear.

/// Precomputed Frobenius rows `FP7_FROB1[i - 1] = (X^i)^p mod (X^7 + X^3 + X + 1)` for `i = 1..=6`.
const FP7_FROB1: [[u32; 7]; 6] = [
    [1722390315, 422145922, 475914070, 911184173, 545313545, 1978497787, 2001030743],
    [145445299, 460064149, 141522035, 1785188546, 353892534, 543413805, 288875565],
    [788006089, 1718801133, 379265611, 1015540112, 1250326467, 710042895, 440907198],
    [405188710, 335015512, 258011696, 425904335, 1438898489, 1356316859, 1644160936],
    [2076340279, 2023485608, 716032347, 387914410, 1897747343, 1090956453, 802114358],
    [1263002134, 768933229, 25866377, 1105298770, 1981728955, 1817979054, 152349854],
];

/// Precomputed squared Frobenius rows `FP7_FROB2[i - 1] = (X^i)^(p^2) mod (X^7 + X^3 + X + 1)` for `i = 1..=6`.
const FP7_FROB2: [[u32; 7]; 6] = [
    [741005754, 41404572, 923705875, 1620040409, 1766699566, 1233365106, 396942480],
    [1181536573, 1197055284, 205664378, 192650221, 930052920, 347981631, 1113541794],
    [958215914, 1351600465, 126228103, 1738817619, 1111709088, 1286458221, 1087014652],
    [800889492, 1535335455, 566807980, 1844204490, 1397066889, 1581764435, 1423464104],
    [1756861409, 1491732599, 1873569729, 736518721, 999737103, 531858488, 1028062503],
    [1525649115, 10866030, 1660607595, 641604811, 1617307966, 837139264, 346600919],
];

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fp7(pub [Fp; 7]);

impl Fp7 {
    pub const ZERO: Fp7 = Fp7([Fp::ZERO; 7]);
    pub const ONE: Fp7 = Fp7([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Fp7([x, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline]
    pub fn scale_fp(self, s: Fp) -> Self {
        Fp7([
            self.0[0] * s,
            self.0[1] * s,
            self.0[2] * s,
            self.0[3] * s,
            self.0[4] * s,
            self.0[5] * s,
            self.0[6] * s,
        ])
    }

    #[inline]
    pub fn sq(self) -> Self {
        self * self
    }

    #[inline]
    pub fn frob(self) -> Self {
        self.apply_frob(&FP7_FROB1)
    }

    #[inline]
    fn apply_frob(self, mat: &[[u32; 7]; 6]) -> Self {
        let a1 = self.0[1].0 as u64;
        let a2 = self.0[2].0 as u64;
        let a3 = self.0[3].0 as u64;
        let a4 = self.0[4].0 as u64;
        let a5 = self.0[5].0 as u64;
        let a6 = self.0[6].0 as u64;
        let mut out = [Fp::ZERO; 7];
        for j in 0..7 {
            let lo = barrett_reduce_u64(
                a1 * (mat[0][j] as u64)
                    + a2 * (mat[1][j] as u64)
                    + a3 * (mat[2][j] as u64)
                    + a4 * (mat[3][j] as u64),
            );
            let hi = barrett_reduce_u64(
                (lo.0 as u64) + a5 * (mat[4][j] as u64) + a6 * (mat[5][j] as u64),
            );
            out[j] = if j == 0 { self.0[0] + hi } else { hi };
        }
        Fp7(out)
    }

    /// Exact Frobenius-norm inversion in `F_p[X]/(X^7 + X^3 + X + 1)`:
    /// `conj = a^(p + p^2 + ... + p^6)`, `norm = (a * conj)_0 ∈ F_p`, `a^{-1} = conj * norm^{-1}`!
    /// Uses ONLY 3 `Fp7` muls + 4 Frobenius maps + 1 base-field `Fp::inv`!
    pub fn inv(self) -> Self {
        debug_assert!(self != Fp7::ZERO);
        let a1 = self.apply_frob(&FP7_FROB1);
        let a2 = self.apply_frob(&FP7_FROB2);
        let a12 = a1 * a2; // a^(p + p^2)
        let a34 = a12.apply_frob(&FP7_FROB2); // a^(p^3 + p^4)
        let a56 = a34.apply_frob(&FP7_FROB2); // a^(p^5 + p^6)
        let conj = (a12 * a34) * a56; // a^(p + ... + p^6)
        // Constant term `c0 = t0 + t11 - t7` of `self * conj` equals exact norm in `F_p`!
        let t0 = self.0[0] * conj.0[0];
        let t7_lo = barrett_reduce_u64(
            (self.0[1].0 as u64) * (conj.0[6].0 as u64)
                + (self.0[2].0 as u64) * (conj.0[5].0 as u64)
                + (self.0[3].0 as u64) * (conj.0[4].0 as u64)
                + (self.0[4].0 as u64) * (conj.0[3].0 as u64),
        );
        let t7 = barrett_reduce_u64(
            (t7_lo.0 as u64)
                + (self.0[5].0 as u64) * (conj.0[2].0 as u64)
                + (self.0[6].0 as u64) * (conj.0[1].0 as u64),
        );
        let t11 = barrett_reduce_u64(
            (self.0[5].0 as u64) * (conj.0[6].0 as u64)
                + (self.0[6].0 as u64) * (conj.0[5].0 as u64),
        );
        let norm = t0 + t11 - t7;
        let res = conj.scale_fp(norm.inv());
        debug_assert_eq!(self * res, Fp7::ONE);
        res
    }
}

impl Add for Fp7 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Fp7([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
            self.0[5] + rhs.0[5],
            self.0[6] + rhs.0[6],
        ])
    }
}
impl AddAssign for Fp7 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl Sub for Fp7 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Fp7([
            self.0[0] - rhs.0[0],
            self.0[1] - rhs.0[1],
            self.0[2] - rhs.0[2],
            self.0[3] - rhs.0[3],
            self.0[4] - rhs.0[4],
            self.0[5] - rhs.0[5],
            self.0[6] - rhs.0[6],
        ])
    }
}
impl SubAssign for Fp7 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl Neg for Fp7 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Fp7([
            -self.0[0], -self.0[1], -self.0[2], -self.0[3], -self.0[4], -self.0[5], -self.0[6],
        ])
    }
}
impl Mul for Fp7 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a0 = self.0[0].0 as u64;
        let a1 = self.0[1].0 as u64;
        let a2 = self.0[2].0 as u64;
        let a3 = self.0[3].0 as u64;
        let a4 = self.0[4].0 as u64;
        let a5 = self.0[5].0 as u64;
        let a6 = self.0[6].0 as u64;
        let b0 = rhs.0[0].0 as u64;
        let b1 = rhs.0[1].0 as u64;
        let b2 = rhs.0[2].0 as u64;
        let b3 = rhs.0[3].0 as u64;
        let b4 = rhs.0[4].0 as u64;
        let b5 = rhs.0[5].0 as u64;
        let b6 = rhs.0[6].0 as u64;

        let t0 = barrett_reduce_u64(a0 * b0);
        let t1 = barrett_reduce_u64(a0 * b1 + a1 * b0);
        let t2 = barrett_reduce_u64(a0 * b2 + a1 * b1 + a2 * b0);
        let t3 = barrett_reduce_u64(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let t4_lo = barrett_reduce_u64(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1);
        let t4 = barrett_reduce_u64((t4_lo.0 as u64) + a4 * b0);
        let t5_lo = barrett_reduce_u64(a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2);
        let t5 = barrett_reduce_u64((t5_lo.0 as u64) + a4 * b1 + a5 * b0);
        let t6_lo = barrett_reduce_u64(a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3);
        let t6 = barrett_reduce_u64((t6_lo.0 as u64) + a4 * b2 + a5 * b1 + a6 * b0);
        let t7_lo = barrett_reduce_u64(a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3);
        let t7 = barrett_reduce_u64((t7_lo.0 as u64) + a5 * b2 + a6 * b1);
        let t8_lo = barrett_reduce_u64(a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3);
        let t8 = barrett_reduce_u64((t8_lo.0 as u64) + a6 * b2);
        let t9 = barrett_reduce_u64(a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3);
        let t10 = barrett_reduce_u64(a4 * b6 + a5 * b5 + a6 * b4);
        let t11 = barrett_reduce_u64(a5 * b6 + a6 * b5);
        let t12 = barrett_reduce_u64(a6 * b6);

        // Exact reduction mod `X^7 + X^3 + X + 1` (matches `KoalaExtensions.lean::Fp7.mul` bit-for-bit):
        Fp7([
            t0 + t11 - t7,
            t1 + t11 + t12 - t7 - t8,
            t2 + t12 - t8 - t9,
            t3 + t11 - t7 - t9 - t10,
            t4 + t12 - t8 - t10 - t11,
            t5 - t9 - t11 - t12,
            t6 - t10 - t12,
        ])
    }
}
impl MulAssign for Fp7 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}

// ============================================================================
// Generic KoalaBear Extension Field Trait (`Fp5` / `Fp6` / `Fp7`)
// ============================================================================

/// Unified trait for KoalaBear zero-scalar-multiply extension fields (`Fp5`, `Fp6`, `Fp7`),
/// enabling zero-cost monomorphized Mixed-Field `GKR(E_gkr) + WHIR(E_pcs)`!
pub trait ExtField:
    Copy
    + Clone
    + Default
    + PartialEq
    + Eq
    + Send
    + Sync
    + std::fmt::Debug
    + Add<Output = Self>
    + AddAssign
    + Sub<Output = Self>
    + SubAssign
    + Neg<Output = Self>
    + Mul<Output = Self>
    + MulAssign
    + 'static
{
    const DEG: usize;
    const ZERO: Self;
    const ONE: Self;

    fn from_fp(x: Fp) -> Self;
    fn coeffs(&self) -> &[Fp];
    fn coeffs_mut(&mut self) -> &mut [Fp];
    fn from_coeffs(c: &[Fp]) -> Self;
    fn scale_fp(self, s: Fp) -> Self;
    fn sq(self) -> Self;
    fn inv(self) -> Self;

    #[inline]
    fn is_base_field(&self) -> bool {
        self.coeffs()[1..].iter().all(|&c| c == Fp::ZERO)
    }

    fn butterfly_slice(lo: &mut [Self], hi: &mut [Self], tw_mont: &[u32], base_j: usize, step: usize);

    /// Multiply two elements in the tensor-product algebra `P[X] / (f_Self(X))` (`len == Self::DEG`)!
    /// Enables exact `O(m)` verifier evaluation of Mixed-Field `E_gkr -> E_pcs` base-field decompositions
    /// with ZERO field-degree divisibility requirement!
    fn mul_tensor_poly<P: ExtField>(a: &[P], b: &[P], out: &mut [P]);
}

impl ExtField for Fp5 {
    const DEG: usize = 5;
    const ZERO: Self = Fp5::ZERO;
    const ONE: Self = Fp5::ONE;

    #[inline]
    fn from_fp(x: Fp) -> Self { Fp5::from_fp(x) }
    #[inline]
    fn coeffs(&self) -> &[Fp] { &self.0 }
    #[inline]
    fn coeffs_mut(&mut self) -> &mut [Fp] { &mut self.0 }
    #[inline]
    fn from_coeffs(c: &[Fp]) -> Self { Fp5([c[0], c[1], c[2], c[3], c[4]]) }
    #[inline]
    fn scale_fp(self, s: Fp) -> Self { Fp5::scale_fp(self, s) }
    #[inline]
    fn sq(self) -> Self { Fp5::sq(self) }
    #[inline]
    fn inv(self) -> Self { Fp5::inv(self) }
    #[inline]
    fn butterfly_slice(lo: &mut [Self], hi: &mut [Self], tw_mont: &[u32], base_j: usize, step: usize) {
        butterfly_fp5_slice(lo, hi, tw_mont, base_j, step);
    }

    fn mul_tensor_poly<P: ExtField>(a: &[P], b: &[P], out: &mut [P]) {
        let mut d = [P::ZERO; 9];
        for i in 0..5 {
            for j in 0..5 {
                d[i + j] += a[i] * b[j];
            }
        }
        // Reduce mod `X^5 + X^2 - 1`
        out[0] = d[0] + d[5] - d[8];
        out[1] = d[1] + d[6];
        out[2] = d[2] - d[5] + d[7] + d[8];
        out[3] = d[3] - d[6] + d[8];
        out[4] = d[4] - d[7];
    }
}

impl ExtField for Fp6 {
    const DEG: usize = 6;
    const ZERO: Self = Fp6::ZERO;
    const ONE: Self = Fp6::ONE;

    #[inline]
    fn from_fp(x: Fp) -> Self { Fp6::from_fp(x) }
    #[inline]
    fn coeffs(&self) -> &[Fp] { &self.0 }
    #[inline]
    fn coeffs_mut(&mut self) -> &mut [Fp] { &mut self.0 }
    #[inline]
    fn from_coeffs(c: &[Fp]) -> Self { Fp6([c[0], c[1], c[2], c[3], c[4], c[5]]) }
    #[inline]
    fn scale_fp(self, s: Fp) -> Self { Fp6::scale_fp(self, s) }
    #[inline]
    fn sq(self) -> Self { Fp6::sq(self) }
    #[inline]
    fn inv(self) -> Self { Fp6::inv(self) }
    #[inline]
    fn butterfly_slice(lo: &mut [Self], hi: &mut [Self], tw_mont: &[u32], base_j: usize, step: usize) {
        butterfly_fp6_slice(lo, hi, tw_mont, base_j, step);
    }

    fn mul_tensor_poly<P: ExtField>(a: &[P], b: &[P], out: &mut [P]) {
        let mut t = [P::ZERO; 11];
        for i in 0..6 {
            for j in 0..6 {
                t[i + j] += a[i] * b[j];
            }
        }
        // Reduce mod `X^6 + X^3 + 1`
        out[0] = t[0] + t[9] - t[6];
        out[1] = t[1] + t[10] - t[7];
        out[2] = t[2] - t[8];
        out[3] = t[3] - t[6];
        out[4] = t[4] - t[7];
        out[5] = t[5] - t[8];
    }
}

impl ExtField for Fp7 {
    const DEG: usize = 7;
    const ZERO: Self = Fp7::ZERO;
    const ONE: Self = Fp7::ONE;

    #[inline]
    fn from_fp(x: Fp) -> Self { Fp7::from_fp(x) }
    #[inline]
    fn coeffs(&self) -> &[Fp] { &self.0 }
    #[inline]
    fn coeffs_mut(&mut self) -> &mut [Fp] { &mut self.0 }
    #[inline]
    fn from_coeffs(c: &[Fp]) -> Self { Fp7([c[0], c[1], c[2], c[3], c[4], c[5], c[6]]) }
    #[inline]
    fn scale_fp(self, s: Fp) -> Self { Fp7::scale_fp(self, s) }
    #[inline]
    fn sq(self) -> Self { Fp7::sq(self) }
    #[inline]
    fn inv(self) -> Self { Fp7::inv(self) }
    #[inline]
    fn butterfly_slice(lo: &mut [Self], hi: &mut [Self], tw_mont: &[u32], base_j: usize, step: usize) {
        butterfly_fp7_slice(lo, hi, tw_mont, base_j, step);
    }

    fn mul_tensor_poly<P: ExtField>(a: &[P], b: &[P], out: &mut [P]) {
        let mut t = [P::ZERO; 13];
        for i in 0..7 {
            for j in 0..7 {
                t[i + j] += a[i] * b[j];
            }
        }
        // Reduce mod `X^7 + X^3 + X + 1`
        out[0] = t[0] + t[11] - t[7];
        out[1] = t[1] + t[11] + t[12] - t[7] - t[8];
        out[2] = t[2] + t[12] - t[8] - t[9];
        out[3] = t[3] + t[11] - t[7] - t[9] - t[10];
        out[4] = t[4] + t[12] - t[8] - t[10] - t[11];
        out[5] = t[5] - t[9] - t[11] - t[12];
        out[6] = t[6] - t[10] - t[12];
    }
}

pub fn pack_ext_slice<E: ExtField>(elems: &[E], out: &mut Vec<u8>) {
    let mut flat = Vec::with_capacity(elems.len() * E::DEG);
    for e in elems {
        flat.extend_from_slice(e.coeffs());
    }
    pack_fp_slice(&flat, out);
}

pub fn unpack_ext_slice<E: ExtField>(data: &[u8], count: usize) -> Option<(Vec<E>, usize)> {
    let (flat, consumed) = unpack_fp_slice(data, count.checked_mul(E::DEG)?)?;
    let mut out = Vec::with_capacity(count);
    for ch in flat.chunks_exact(E::DEG) {
        out.push(E::from_coeffs(ch));
    }
    Some((out, consumed))
}

// ============================================================================
// Tight 31-bit Bit-Packing for KoalaBear `Fp` and `Fp5` (saves 3.125% proof bytes!)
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

pub fn pack_fp5_slice(elems: &[Fp5], out: &mut Vec<u8>) {
    let mut flat = Vec::with_capacity(elems.len() * 5);
    for e in elems {
        flat.extend_from_slice(&e.0);
    }
    pack_fp_slice(&flat, out);
}

pub fn unpack_fp5_slice(data: &[u8], count: usize) -> Option<(Vec<Fp5>, usize)> {
    let (flat, consumed) = unpack_fp_slice(data, count * 5)?;
    let mut out = Vec::with_capacity(count);
    for ch in flat.chunks_exact(5) {
        out.push(Fp5([ch[0], ch[1], ch[2], ch[3], ch[4]]));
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

// ============================================================================
// 4-Wide ARM64 NEON SIMD Montgomery Butterflies (Zero External Crates!)
// ============================================================================

#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn neon_add_mod(
    u: std::arch::aarch64::uint32x4_t,
    v: std::arch::aarch64::uint32x4_t,
    vp: std::arch::aarch64::uint32x4_t,
) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    let s = vaddq_u32(u, v);
    let mask = vcgeq_u32(s, vp);
    vsubq_u32(s, vandq_u32(mask, vp))
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn neon_sub_mod(
    u: std::arch::aarch64::uint32x4_t,
    v: std::arch::aarch64::uint32x4_t,
    vp: std::arch::aarch64::uint32x4_t,
) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    let d = vsubq_u32(u, v);
    let mask = vcltq_u32(u, v);
    vaddq_u32(d, vandq_u32(mask, vp))
}

/// Exact 4-wide NEON Montgomery multiply: given canonical `a ∈ [0, p)` and `b_mont = b * 2^32 mod p`,
/// returns canonical `(a * b) mod p ∈ [0, p)` (never overflows u64: `p^2 + (2^32-1)*p < 3*2^62 < 2^64`).
#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn neon_mont_mul(
    a: std::arch::aarch64::uint32x4_t,
    b_mont: std::arch::aarch64::uint32x4_t,
    vp: std::arch::aarch64::uint32x4_t,
    vmu: std::arch::aarch64::uint32x4_t,
) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    let prod_lo = vmull_u32(vget_low_u32(a), vget_low_u32(b_mont));
    let prod_hi = vmull_high_u32(a, b_mont);
    let ab_lo = vmulq_u32(a, b_mont);
    let q = vmulq_u32(ab_lo, vmu);
    let sum_lo = vmlal_u32(prod_lo, vget_low_u32(q), vget_low_u32(vp));
    let sum_hi = vmlal_high_u32(prod_hi, q, vp);
    let res = vuzp2q_u32(vreinterpretq_u32_u64(sum_lo), vreinterpretq_u32_u64(sum_hi));
    let mask = vcgeq_u32(res, vp);
    vsubq_u32(res, vandq_u32(mask, vp))
}

/// Scalar Montgomery multiply helper (used on non-aarch64 with pre-scaled `tw_mont` tables).
#[inline(always)]
fn scalar_mont_mul(a: Fp, b_mont: u32) -> Fp {
    let prod = (a.0 as u64) * (b_mont as u64);
    let q = (prod as u32).wrapping_mul(KOALA_MONT_MU);
    let mut t = ((prod + (q as u64) * (KOALA_P as u64)) >> 32) as u32;
    if t >= KOALA_P {
        t -= KOALA_P;
    }
    Fp(t)
}

/// Precompute Montgomery-scaled twiddle table `[1*R, w*R, w^2*R, ..., w^(N/2-1)*R]` (`len = 2^(log_n-1)`).
pub fn build_twiddles_mont(log_n: u32) -> Vec<u32> {
    if log_n == 0 {
        return Vec::new();
    }
    let half = 1usize << (log_n - 1);
    let w_n = Fp::two_adic_root(log_n);
    let r_fp = Fp(KOALA_R_MOD_P);
    let mut tw = Vec::with_capacity(half);
    let mut cur = r_fp;
    for _ in 0..half {
        tw.push(cur.0);
        cur *= w_n;
    }
    tw
}

/// Butterfly loop over `(lo, hi)` of length `half` using Montgomery twiddles `tw_mont[j * step]`.
#[inline]
fn butterfly_fp_slice(lo: &mut [Fp], hi: &mut [Fp], tw_mont: &[u32], base_j: usize, step: usize) {
    let len = lo.len();
    #[cfg(target_arch = "aarch64")]
    {
        if len >= 4 {
            use std::arch::aarch64::*;
            unsafe {
                let vp = vdupq_n_u32(KOALA_P);
                let vmu = vdupq_n_u32(KOALA_MONT_MU);
                let lp = lo.as_mut_ptr() as *mut u32;
                let hp = hi.as_mut_ptr() as *mut u32;
                let mut j = 0usize;
                if step == 1 {
                    let tp = tw_mont.as_ptr().add(base_j);
                    while j + 4 <= len {
                        let u = vld1q_u32(lp.add(j));
                        let v = vld1q_u32(hp.add(j));
                        let tw = vld1q_u32(tp.add(j));
                        vst1q_u32(lp.add(j), neon_add_mod(u, v, vp));
                        let d = neon_sub_mod(u, v, vp);
                        vst1q_u32(hp.add(j), neon_mont_mul(d, tw, vp, vmu));
                        j += 4;
                    }
                } else {
                    while j + 4 <= len {
                        let u = vld1q_u32(lp.add(j));
                        let v = vld1q_u32(hp.add(j));
                        let idx0 = (base_j + j) * step;
                        let tw_arr = [
                            *tw_mont.get_unchecked(idx0),
                            *tw_mont.get_unchecked(idx0 + step),
                            *tw_mont.get_unchecked(idx0 + 2 * step),
                            *tw_mont.get_unchecked(idx0 + 3 * step),
                        ];
                        let tw = vld1q_u32(tw_arr.as_ptr());
                        vst1q_u32(lp.add(j), neon_add_mod(u, v, vp));
                        let d = neon_sub_mod(u, v, vp);
                        vst1q_u32(hp.add(j), neon_mont_mul(d, tw, vp, vmu));
                        j += 4;
                    }
                }
                while j < len {
                    let u = lo[j];
                    let v = hi[j];
                    lo[j] = u + v;
                    hi[j] = scalar_mont_mul(u - v, tw_mont[(base_j + j) * step]);
                    j += 1;
                }
            }
            return;
        }
    }
    for j in 0..len {
        let u = lo[j];
        let v = hi[j];
        lo[j] = u + v;
        hi[j] = scalar_mont_mul(u - v, tw_mont[(base_j + j) * step]);
    }
}

/// Butterfly loop over `(lo, hi)` of `Fp5` elements: lanes `0..4` via 4-wide NEON SIMD + lane `4` scalar!
#[inline]
fn butterfly_fp5_slice(lo: &mut [Fp5], hi: &mut [Fp5], tw_mont: &[u32], base_j: usize, step: usize) {
    let len = lo.len();
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::*;
        unsafe {
            let vp = vdupq_n_u32(KOALA_P);
            let vmu = vdupq_n_u32(KOALA_MONT_MU);
            let lp = lo.as_mut_ptr() as *mut u32;
            let hp = hi.as_mut_ptr() as *mut u32;
            for j in 0..len {
                let off = j * 5;
                let tw_s = *tw_mont.get_unchecked((base_j + j) * step);
                let u = vld1q_u32(lp.add(off));
                let v = vld1q_u32(hp.add(off));
                let tw = vdupq_n_u32(tw_s);
                vst1q_u32(lp.add(off), neon_add_mod(u, v, vp));
                let d = neon_sub_mod(u, v, vp);
                vst1q_u32(hp.add(off), neon_mont_mul(d, tw, vp, vmu));
                let u4 = Fp(*lp.add(off + 4));
                let v4 = Fp(*hp.add(off + 4));
                *lp.add(off + 4) = (u4 + v4).0;
                *hp.add(off + 4) = scalar_mont_mul(u4 - v4, tw_s).0;
            }
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    for j in 0..len {
        let u = lo[j];
        let v = hi[j];
        let tw = tw_mont[(base_j + j) * step];
        lo[j] = u + v;
        let d = u - v;
        hi[j] = Fp5([
            scalar_mont_mul(d.0[0], tw),
            scalar_mont_mul(d.0[1], tw),
            scalar_mont_mul(d.0[2], tw),
            scalar_mont_mul(d.0[3], tw),
            scalar_mont_mul(d.0[4], tw),
        ]);
    }
}

/// Butterfly loop over `(lo, hi)` of `Fp6` elements: lanes `0..4` via 4-wide NEON SIMD + lanes `4..6` scalar!
#[inline]
fn butterfly_fp6_slice(lo: &mut [Fp6], hi: &mut [Fp6], tw_mont: &[u32], base_j: usize, step: usize) {
    let len = lo.len();
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::*;
        unsafe {
            let vp = vdupq_n_u32(KOALA_P);
            let vmu = vdupq_n_u32(KOALA_MONT_MU);
            let lp = lo.as_mut_ptr() as *mut u32;
            let hp = hi.as_mut_ptr() as *mut u32;
            for j in 0..len {
                let off = j * 6;
                let tw_s = *tw_mont.get_unchecked((base_j + j) * step);
                let u = vld1q_u32(lp.add(off));
                let v = vld1q_u32(hp.add(off));
                let tw = vdupq_n_u32(tw_s);
                vst1q_u32(lp.add(off), neon_add_mod(u, v, vp));
                let d = neon_sub_mod(u, v, vp);
                vst1q_u32(hp.add(off), neon_mont_mul(d, tw, vp, vmu));
                for lane in 4..6 {
                    let ul = Fp(*lp.add(off + lane));
                    let vl = Fp(*hp.add(off + lane));
                    *lp.add(off + lane) = (ul + vl).0;
                    *hp.add(off + lane) = scalar_mont_mul(ul - vl, tw_s).0;
                }
            }
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    for j in 0..len {
        let u = lo[j];
        let v = hi[j];
        let tw = tw_mont[(base_j + j) * step];
        lo[j] = u + v;
        let d = u - v;
        hi[j] = Fp6([
            scalar_mont_mul(d.0[0], tw),
            scalar_mont_mul(d.0[1], tw),
            scalar_mont_mul(d.0[2], tw),
            scalar_mont_mul(d.0[3], tw),
            scalar_mont_mul(d.0[4], tw),
            scalar_mont_mul(d.0[5], tw),
        ]);
    }
}

/// Butterfly loop over `(lo, hi)` of `Fp7` elements: lanes `0..4` via 4-wide NEON SIMD + lanes `4..7` scalar!
#[inline]
fn butterfly_fp7_slice(lo: &mut [Fp7], hi: &mut [Fp7], tw_mont: &[u32], base_j: usize, step: usize) {
    let len = lo.len();
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::*;
        unsafe {
            let vp = vdupq_n_u32(KOALA_P);
            let vmu = vdupq_n_u32(KOALA_MONT_MU);
            let lp = lo.as_mut_ptr() as *mut u32;
            let hp = hi.as_mut_ptr() as *mut u32;
            for j in 0..len {
                let off = j * 7;
                let tw_s = *tw_mont.get_unchecked((base_j + j) * step);
                let u = vld1q_u32(lp.add(off));
                let v = vld1q_u32(hp.add(off));
                let tw = vdupq_n_u32(tw_s);
                vst1q_u32(lp.add(off), neon_add_mod(u, v, vp));
                let d = neon_sub_mod(u, v, vp);
                vst1q_u32(hp.add(off), neon_mont_mul(d, tw, vp, vmu));
                for lane in 4..7 {
                    let ul = Fp(*lp.add(off + lane));
                    let vl = Fp(*hp.add(off + lane));
                    *lp.add(off + lane) = (ul + vl).0;
                    *hp.add(off + lane) = scalar_mont_mul(ul - vl, tw_s).0;
                }
            }
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    for j in 0..len {
        let u = lo[j];
        let v = hi[j];
        let tw = tw_mont[(base_j + j) * step];
        lo[j] = u + v;
        let d = u - v;
        hi[j] = Fp7([
            scalar_mont_mul(d.0[0], tw),
            scalar_mont_mul(d.0[1], tw),
            scalar_mont_mul(d.0[2], tw),
            scalar_mont_mul(d.0[3], tw),
            scalar_mont_mul(d.0[4], tw),
            scalar_mont_mul(d.0[5], tw),
            scalar_mont_mul(d.0[6], tw),
        ]);
    }
}

/// Cache-local recursive/iterative DIF NTT over any `E: ExtField`!
fn ntt_dif_ext_local<E: ExtField>(blk: &mut [E], tw_mont: &[u32], step: usize) {
    let len = blk.len();
    if len <= 1024 {
        let mut half = len / 2;
        let mut cur_step = step;
        while half >= 1 {
            let sub_len = half * 2;
            for sub in blk.chunks_exact_mut(sub_len) {
                let (lo, hi) = sub.split_at_mut(half);
                E::butterfly_slice(lo, hi, tw_mont, 0, cur_step);
            }
            half >>= 1;
            cur_step <<= 1;
        }
        return;
    }
    let half = len / 2;
    let (lo, hi) = blk.split_at_mut(half);
    E::butterfly_slice(lo, hi, tw_mont, 0, step);
    ntt_dif_ext_local(lo, tw_mont, step << 1);
    ntt_dif_ext_local(hi, tw_mont, step << 1);
}

pub fn ntt_dif_ext_bitrev_with_twiddles<E: ExtField>(buf: &mut [E], tw_mont: &[u32]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if n < 16384 {
        ntt_dif_ext_local(buf, tw_mont, 1);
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
                            ntt_dif_ext_local(blk, tw_mont, step);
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
                        E::butterfly_slice(lc, hc, tw_mont, base_j, step);
                    });
                }
            });
        }
        half >>= 1;
        step <<= 1;
    }
}

pub fn ntt_dif_ext_bitrev<E: ExtField>(buf: &mut [E]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }
    let tw_mont = build_twiddles_mont(log_n);
    ntt_dif_ext_bitrev_with_twiddles(buf, &tw_mont);
}

pub fn ntt_dif_ext_shifted_serial<E: ExtField>(coeffs: &[E], shift: Fp, buf: &mut [E], tw_mont: &[u32]) {
    let sub_len = buf.len();
    assert!(coeffs.len() <= sub_len);
    if shift == Fp::ONE {
        buf[..coeffs.len()].copy_from_slice(coeffs);
    } else {
        let mut a_pow = Fp::ONE;
        for (d, &cv) in buf[..coeffs.len()].iter_mut().zip(coeffs.iter()) {
            *d = cv.scale_fp(a_pow);
            a_pow *= shift;
        }
    }
    if coeffs.len() < sub_len {
        buf[coeffs.len()..].fill(E::ZERO);
    }
    if sub_len > 1 {
        ntt_dif_ext_local(buf, tw_mont, 1);
    }
}

pub fn ntt_dif_ext_shifted_into<E: ExtField>(coeffs: &[E], shift: Fp, buf: &mut [E], tw_mont: &[u32]) {
    let sub_len = buf.len();
    assert!(coeffs.len() <= sub_len);
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if shift == Fp::ONE {
        buf[..coeffs.len()].copy_from_slice(coeffs);
    } else if coeffs.len() < 4096 {
        let mut a_pow = Fp::ONE;
        for (d, &cv) in buf[..coeffs.len()].iter_mut().zip(coeffs.iter()) {
            *d = cv.scale_fp(a_pow);
            a_pow *= shift;
        }
    } else {
        let chunk = (coeffs.len() + n_threads - 1) / n_threads;
        thread::scope(|s| {
            for (t, (d_ch, c_ch)) in buf[..coeffs.len()]
                .chunks_mut(chunk)
                .zip(coeffs.chunks(chunk))
                .enumerate()
            {
                let start = (t * chunk) as u64;
                s.spawn(move || {
                    let mut a_pow = shift.pow(start);
                    for (d, &cv) in d_ch.iter_mut().zip(c_ch.iter()) {
                        *d = cv.scale_fp(a_pow);
                        a_pow *= shift;
                    }
                });
            }
        });
    }
    if coeffs.len() < sub_len {
        let rem = &mut buf[coeffs.len()..];
        if rem.len() >= 16384 {
            let chunk = (rem.len() + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for ch in rem.chunks_mut(chunk) {
                    s.spawn(move || ch.fill(E::ZERO));
                }
            });
        } else {
            rem.fill(E::ZERO);
        }
    }
    ntt_dif_ext_bitrev_with_twiddles(buf, tw_mont);
}

/// Cache-local recursive/iterative DIF NTT on a single independent block of size `blk.len()`.
/// Splits recursively down to L1-cache-resident size (`<= 4096` elems = 16 KB) so the last 12 stages
/// run 100% inside L1 cache with 4-wide NEON SIMD and ZERO DRAM round-trips!
fn ntt_dif_fp_local(blk: &mut [Fp], tw_mont: &[u32], step: usize) {
    let len = blk.len();
    if len <= 4096 {
        let mut half = len / 2;
        let mut cur_step = step;
        while half >= 1 {
            let sub_len = half * 2;
            for sub in blk.chunks_exact_mut(sub_len) {
                let (lo, hi) = sub.split_at_mut(half);
                butterfly_fp_slice(lo, hi, tw_mont, 0, cur_step);
            }
            half >>= 1;
            cur_step <<= 1;
        }
        return;
    }
    let half = len / 2;
    let (lo, hi) = blk.split_at_mut(half);
    butterfly_fp_slice(lo, hi, tw_mont, 0, step);
    ntt_dif_fp_local(lo, tw_mont, step << 1);
    ntt_dif_fp_local(hi, tw_mont, step << 1);
}

/// Internal DIF radix-2 NTT over `Fp` using Montgomery-scaled twiddles of length `buf.len() / 2`.
pub fn ntt_dif_fp_bitrev_with_twiddles(buf: &mut [Fp], tw_mont: &[u32]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }

    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if n < 32768 {
        ntt_dif_fp_local(buf, tw_mont, 1);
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
                            ntt_dif_fp_local(blk, tw_mont, step);
                        }
                    });
                }
            });
            return;
        }
        for blk in buf.chunks_exact_mut(block_len) {
            let (lo, hi) = blk.split_at_mut(half);
            let chunk_sz = ((half + n_threads - 1) / n_threads + 3) & !3;
            thread::scope(|s| {
                for (t_idx, (lc, hc)) in lo
                    .chunks_mut(chunk_sz)
                    .zip(hi.chunks_mut(chunk_sz))
                    .enumerate()
                {
                    let base_j = t_idx * chunk_sz;
                    s.spawn(move || {
                        butterfly_fp_slice(lc, hc, tw_mont, base_j, step);
                    });
                }
            });
        }
        half >>= 1;
        step <<= 1;
    }
}

/// Parallel DIF Radix-2 NTT over `Fp`: outputs `evals_br[idx] = f(w^(bit_reverse(idx, log_n)))` in place!
pub fn ntt_dif_fp_bitrev(buf: &mut [Fp]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }
    let tw_mont = build_twiddles_mont(log_n);
    ntt_dif_fp_bitrev_with_twiddles(buf, &tw_mont);
}

/// Single-threaded, L2-cache-local shifted DIF NTT over `Fp` into caller's scratch `buf` (`len = 2^chunk_log2`).
/// Designed for outer chunk-level parallelism (one `thread::scope` across all sub-cosets, zero barriers!).
pub fn ntt_dif_fp_shifted_serial(coeffs: &[Fp], shift: Fp, buf: &mut [Fp], tw_mont: &[u32]) {
    let sub_len = buf.len();
    assert!(coeffs.len() <= sub_len);
    if shift == Fp::ONE {
        buf[..coeffs.len()].copy_from_slice(coeffs);
    } else {
        let mut a_pow = Fp::ONE;
        for (d, &cv) in buf[..coeffs.len()].iter_mut().zip(coeffs.iter()) {
            *d = cv * a_pow;
            a_pow *= shift;
        }
    }
    if coeffs.len() < sub_len {
        buf[coeffs.len()..].fill(Fp::ZERO);
    }
    if sub_len > 1 {
        ntt_dif_fp_local(buf, tw_mont, 1);
    }
}

/// Fill `buf` (`len = 2^chunk_log2`) with bit-reversed evaluations of `coeffs` on shifted coset `shift * H_{chunk_log2}`!
/// Enables L2-cache-resident streaming sub-coset WHIR commitment (`4 MB` peak NTT buffer instead of `64–537 MB`).
pub fn ntt_dif_fp_shifted_into(coeffs: &[Fp], shift: Fp, buf: &mut [Fp], tw_mont: &[u32]) {
    let sub_len = buf.len();
    assert!(coeffs.len() <= sub_len);
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if shift == Fp::ONE {
        buf[..coeffs.len()].copy_from_slice(coeffs);
    } else {
        let chunk = (coeffs.len() + n_threads - 1) / n_threads;
        thread::scope(|s| {
            for (t, (d_ch, c_ch)) in buf[..coeffs.len()]
                .chunks_mut(chunk)
                .zip(coeffs.chunks(chunk))
                .enumerate()
            {
                let start = (t * chunk) as u64;
                s.spawn(move || {
                    let mut a_pow = shift.pow(start);
                    for (d, &cv) in d_ch.iter_mut().zip(c_ch.iter()) {
                        *d = cv * a_pow;
                        a_pow *= shift;
                    }
                });
            }
        });
    }
    if coeffs.len() < sub_len {
        let rem = &mut buf[coeffs.len()..];
        if rem.len() >= 65536 {
            let chunk = (rem.len() + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for ch in rem.chunks_mut(chunk) {
                    s.spawn(move || ch.fill(Fp::ZERO));
                }
            });
        } else {
            rem.fill(Fp::ZERO);
        }
    }
    ntt_dif_fp_bitrev_with_twiddles(buf, tw_mont);
}

/// Fill `buf` (`len = 2^sub_log2`) with bit-reversed evaluations of `coeffs` on coset `3^coset_c * H_{sub_log2}`!
pub fn ntt_dif_fp_coset_into(coeffs: &[Fp], coset_c: usize, buf: &mut [Fp], tw_mont: &[u32]) {
    let shift = if coset_c == 0 {
        Fp::ONE
    } else {
        Fp(KOALA_W).pow(coset_c as u64)
    };
    ntt_dif_fp_shifted_into(coeffs, shift, buf, tw_mont);
}

/// Cache-local recursive/iterative DIF NTT over `Fp5` (4-wide NEON SIMD + lane 4 scalar!).
fn ntt_dif_fp5_local(blk: &mut [Fp5], tw_mont: &[u32], step: usize) {
    let len = blk.len();
    if len <= 1024 {
        let mut half = len / 2;
        let mut cur_step = step;
        while half >= 1 {
            let sub_len = half * 2;
            for sub in blk.chunks_exact_mut(sub_len) {
                let (lo, hi) = sub.split_at_mut(half);
                butterfly_fp5_slice(lo, hi, tw_mont, 0, cur_step);
            }
            half >>= 1;
            cur_step <<= 1;
        }
        return;
    }
    let half = len / 2;
    let (lo, hi) = blk.split_at_mut(half);
    butterfly_fp5_slice(lo, hi, tw_mont, 0, step);
    ntt_dif_fp5_local(lo, tw_mont, step << 1);
    ntt_dif_fp5_local(hi, tw_mont, step << 1);
}

pub fn ntt_dif_fp5_bitrev_with_twiddles(buf: &mut [Fp5], tw_mont: &[u32]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }

    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if n < 16384 {
        ntt_dif_fp5_local(buf, tw_mont, 1);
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
                            ntt_dif_fp5_local(blk, tw_mont, step);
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
                        butterfly_fp5_slice(lc, hc, tw_mont, base_j, step);
                    });
                }
            });
        }
        half >>= 1;
        step <<= 1;
    }
}

/// Parallel DIF Radix-2 NTT over `Fp5`: outputs `evals_br[idx] = f(w^(bit_reverse(idx, log_n)))`!
pub fn ntt_dif_fp5_bitrev(buf: &mut [Fp5]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let log_n = n.trailing_zeros();
    if log_n == 0 {
        return;
    }
    let tw_mont = build_twiddles_mont(log_n);
    ntt_dif_fp5_bitrev_with_twiddles(buf, &tw_mont);
}

/// Single-threaded, L2-cache-local shifted DIF NTT over `Fp5` into caller's scratch `buf` (`len = 2^chunk_log2`).
/// Designed for outer chunk-level parallelism (one `thread::scope` across all sub-cosets, zero barriers!).
pub fn ntt_dif_fp5_shifted_serial(coeffs: &[Fp5], shift: Fp, buf: &mut [Fp5], tw_mont: &[u32]) {
    let sub_len = buf.len();
    assert!(coeffs.len() <= sub_len);
    if shift == Fp::ONE {
        buf[..coeffs.len()].copy_from_slice(coeffs);
    } else {
        let mut a_pow = Fp::ONE;
        for (d, &cv) in buf[..coeffs.len()].iter_mut().zip(coeffs.iter()) {
            *d = cv.scale_fp(a_pow);
            a_pow *= shift;
        }
    }
    if coeffs.len() < sub_len {
        buf[coeffs.len()..].fill(Fp5::ZERO);
    }
    if sub_len > 1 {
        ntt_dif_fp5_local(buf, tw_mont, 1);
    }
}

/// Fill `buf` (`len = 2^chunk_log2`) with bit-reversed `Fp5` evaluations of `coeffs` on shifted coset `shift * H_{chunk_log2}`!
/// Enables L2-cache-resident streaming sub-coset `Fp5` WHIR commitment (`5 MB` peak NTT buffer instead of `335 MB`!).
pub fn ntt_dif_fp5_shifted_into(coeffs: &[Fp5], shift: Fp, buf: &mut [Fp5], tw_mont: &[u32]) {
    let sub_len = buf.len();
    assert!(coeffs.len() <= sub_len);
    let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    if shift == Fp::ONE {
        buf[..coeffs.len()].copy_from_slice(coeffs);
    } else if coeffs.len() < 4096 {
        let mut a_pow = Fp::ONE;
        for (d, &cv) in buf[..coeffs.len()].iter_mut().zip(coeffs.iter()) {
            *d = cv.scale_fp(a_pow);
            a_pow *= shift;
        }
    } else {
        let chunk = (coeffs.len() + n_threads - 1) / n_threads;
        thread::scope(|s| {
            for (t, (d_ch, c_ch)) in buf[..coeffs.len()]
                .chunks_mut(chunk)
                .zip(coeffs.chunks(chunk))
                .enumerate()
            {
                let start = (t * chunk) as u64;
                s.spawn(move || {
                    let mut a_pow = shift.pow(start);
                    for (d, &cv) in d_ch.iter_mut().zip(c_ch.iter()) {
                        *d = cv.scale_fp(a_pow);
                        a_pow *= shift;
                    }
                });
            }
        });
    }
    if coeffs.len() < sub_len {
        let rem = &mut buf[coeffs.len()..];
        if rem.len() >= 16384 {
            let chunk = (rem.len() + n_threads - 1) / n_threads;
            thread::scope(|s| {
                for ch in rem.chunks_mut(chunk) {
                    s.spawn(move || ch.fill(Fp5::ZERO));
                }
            });
        } else {
            rem.fill(Fp5::ZERO);
        }
    }
    ntt_dif_fp5_bitrev_with_twiddles(buf, tw_mont);
}

/// Fill `buf` (`len = 2^sub_log2`) with bit-reversed `Fp5` evaluations of `coeffs` on coset `3^coset_c * H_{sub_log2}`!
pub fn ntt_dif_fp5_coset_into(coeffs: &[Fp5], coset_c: usize, buf: &mut [Fp5], tw_mont: &[u32]) {
    let shift = if coset_c == 0 {
        Fp::ONE
    } else {
        Fp(KOALA_W).pow(coset_c as u64)
    };
    ntt_dif_fp5_shifted_into(coeffs, shift, buf, tw_mont);
}

/// General multi-coset base-field coset evaluator (`1 <= coset_count <= 127`, `dom_base_log2 <= 24`,
/// supporting both `H_24` and half-step `H_23` / `H_21` multi-coset domains!).
pub fn eval_bitrev_coset_fp_multi(
    coeffs: &[Fp],
    leaf_idx: usize,
    dom_base_log2: u32,
    coset_count: usize,
    fold_k: u32,
) -> Vec<Fp> {
    let coset_sz = 1usize << fold_k;
    assert!(coeffs.len() % coset_sz == 0);
    assert!(dom_base_log2 <= 24 && (1..=127).contains(&coset_count));
    let local_bits = dom_base_log2 - fold_k;
    let coset_c = leaf_idx >> local_bits;
    debug_assert!(coset_c < coset_count);
    let local_l = leaf_idx & ((1usize << local_bits) - 1);
    let shift = if coset_c == 0 {
        Fp::ONE
    } else {
        Fp(KOALA_W).pow(coset_c as u64)
    };
    let w_dom = Fp::two_adic_root(dom_base_log2);
    let e0 = bit_reverse(local_l, local_bits) as u64;
    let x0 = shift * w_dom.pow(e0);
    let y = x0.pow(coset_sz as u64);

    let mut b = vec![Fp::ZERO; coset_sz];
    #[cfg(target_arch = "aarch64")]
    {
        if coset_sz >= 4 {
            use std::arch::aarch64::*;
            let y_mont = (y * Fp(KOALA_R_MOD_P)).0;
            unsafe {
                let vp = vdupq_n_u32(KOALA_P);
                let vmu = vdupq_n_u32(KOALA_MONT_MU);
                let vy = vdupq_n_u32(y_mont);
                let bp = b.as_mut_ptr() as *mut u32;
                for chunk in coeffs.chunks_exact(coset_sz).rev() {
                    let cp = chunk.as_ptr() as *const u32;
                    let mut r = 0usize;
                    while r + 4 <= coset_sz {
                        let bv = vld1q_u32(bp.add(r));
                        let cv = vld1q_u32(cp.add(r));
                        let prod = neon_mont_mul(bv, vy, vp, vmu);
                        vst1q_u32(bp.add(r), neon_add_mod(prod, cv, vp));
                        r += 4;
                    }
                }
            }
        } else {
            for chunk in coeffs.chunks_exact(coset_sz).rev() {
                for r in 0..coset_sz {
                    b[r] = b[r] * y + chunk[r];
                }
            }
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    for chunk in coeffs.chunks_exact(coset_sz).rev() {
        for r in 0..coset_sz {
            b[r] = b[r] * y + chunk[r];
        }
    }

    let mut xp = Fp::ONE;
    for r in 0..coset_sz {
        b[r] *= xp;
        xp *= x0;
    }
    ntt_dif_fp_bitrev(&mut b);
    b
}

/// Evaluate ONLY a single bit-reversed coset `leaf_idx` (size `2^fold_k`) of `coeffs` over `Fp`
/// in `O(coeffs.len())` time without ever materializing the full `2^domain_log2` codeword in RAM!
pub fn eval_bitrev_coset_fp(
    coeffs: &[Fp],
    leaf_idx: usize,
    domain_log2: u32,
    fold_k: u32,
) -> Vec<Fp> {
    let (dom_base, cosets) = if domain_log2 <= 24 {
        (domain_log2, 1usize)
    } else {
        (24u32, 1usize << (domain_log2 - 24))
    };
    eval_bitrev_coset_fp_multi(coeffs, leaf_idx, dom_base, cosets, fold_k)
}

/// General multi-coset extension-field coset evaluator over any `E: ExtField`.
pub fn eval_bitrev_coset_ext_multi<E: ExtField>(
    coeffs: &[E],
    leaf_idx: usize,
    dom_base_log2: u32,
    coset_count: usize,
    fold_k: u32,
) -> Vec<E> {
    let coset_sz = 1usize << fold_k;
    assert!(coeffs.len() % coset_sz == 0);
    assert!(dom_base_log2 <= 24 && (1..=127).contains(&coset_count));
    let local_bits = dom_base_log2 - fold_k;
    let coset_c = leaf_idx >> local_bits;
    debug_assert!(coset_c < coset_count);
    let local_l = leaf_idx & ((1usize << local_bits) - 1);
    let shift = if coset_c == 0 {
        Fp::ONE
    } else {
        Fp(KOALA_W).pow(coset_c as u64)
    };
    let w_dom = Fp::two_adic_root(dom_base_log2);
    let e0 = bit_reverse(local_l, local_bits) as u64;
    let x0 = shift * w_dom.pow(e0);
    let y = x0.pow(coset_sz as u64);

    let mut b = vec![E::ZERO; coset_sz];
    for chunk in coeffs.chunks_exact(coset_sz).rev() {
        for r in 0..coset_sz {
            b[r] = b[r].scale_fp(y) + chunk[r];
        }
    }
    let mut xp = Fp::ONE;
    for r in 0..coset_sz {
        b[r] = b[r].scale_fp(xp);
        xp *= x0;
    }
    ntt_dif_ext_bitrev(&mut b);
    b
}

/// Evaluate ONLY a single bit-reversed coset `leaf_idx` (size `2^fold_k`) of `coeffs` over `Fp5`
/// in `O(coeffs.len())` time (zero `1 GB` full-codeword RAM allocation!).
pub fn eval_bitrev_coset_fp5(
    coeffs: &[Fp5],
    leaf_idx: usize,
    domain_log2: u32,
    fold_k: u32,
) -> Vec<Fp5> {
    let (dom_base, cosets) = if domain_log2 <= 24 {
        (domain_log2, 1usize)
    } else {
        (24u32, 1usize << (domain_log2 - 24))
    };
    eval_bitrev_coset_ext_multi(coeffs, leaf_idx, dom_base, cosets, fold_k)
}

/// Exact WHIR/FRI coset folding in bit-reversed order over ANY `E: ExtField` and ANY multi-coset
/// domain `3^c * H_{dom_base_log2}` (`0 <= c < coset_count <= 127`, `dom_base_log2 <= 24`)!
pub fn fold_bitrev_coset_ext_multi<E: ExtField>(
    coset_evals: &[E],
    coset_idx: usize,
    dom_base_log2: u32,
    coset_count: usize,
    alphas: &[E],
) -> (E, Fp) {
    let k = alphas.len();
    assert_eq!(coset_evals.len(), 1usize << k);
    assert!(dom_base_log2 <= 24 && (1..=127).contains(&coset_count));
    let local_bits = dom_base_log2 - (k as u32);
    let coset_c = coset_idx >> local_bits;
    debug_assert!(coset_c < coset_count);
    let local_l = coset_idx & ((1usize << local_bits) - 1);
    let shift = if coset_c == 0 {
        Fp::ONE
    } else {
        Fp(KOALA_W).pow(coset_c as u64)
    };
    let w_dom = Fp::two_adic_root(dom_base_log2);

    let base_idx = local_l << k;
    let mut xs: Vec<Fp> = (0..(1usize << k))
        .map(|off| {
            let exp = bit_reverse(base_idx + off, dom_base_log2) as u64;
            shift * w_dom.pow(exp)
        })
        .collect();
    let mut vals = coset_evals.to_vec();

    for &alpha in alphas {
        let one_minus_a = E::ONE - alpha;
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

/// Exact WHIR/FRI coset folding in bit-reversed order (single-coset `<= 2^24` AND multi-coset `2^25..2^30`)!
pub fn fold_bitrev_coset(
    coset_evals: &[Fp5],
    coset_idx: usize,
    domain_log2: u32,
    alphas: &[Fp5],
) -> (Fp5, Fp) {
    let (dom_base, cosets) = if domain_log2 <= 24 {
        (domain_log2, 1usize)
    } else {
        (24u32, 1usize << (domain_log2 - 24))
    };
    fold_bitrev_coset_ext_multi(coset_evals, coset_idx, dom_base, cosets, alphas)
}
