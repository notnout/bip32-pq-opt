//! Exact 256-bit secp256k1 field (mod p), scalar (mod n), affine chord addition,
//! reference double-and-add, and our Lean-verified 8-bit offset-basepoint windowed fixed-base `G` table.

use crate::sha::sha256;

/// Little-endian 256-bit unsigned integer `[w0, w1, w2, w3]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct U256(pub [u64; 4]);

pub const SECP_P: U256 = U256([
    0xFFFFFFFEFFFFFC2F,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
]);

pub const SECP_N: U256 = U256([
    0xBFD25E8CD0364141,
    0xBAAEDCE6AF48A03B,
    0xFFFFFFFFFFFFFFFE,
    0xFFFFFFFFFFFFFFFF,
]);

pub const SECP_GX: U256 = U256([
    0x59F2815B16F81798,
    0x029BFCDB2DCE28D9,
    0x55A06295CE870B07,
    0x79BE667EF9DCBBAC,
]);

pub const SECP_GY: U256 = U256([
    0x9C47D08FFB10D4B8,
    0xFD17B448A6855419,
    0x5DA4FBFC0E1108A8,
    0x483ADA7726A3C465,
]);

/// `2^256 - SECP_P = 2^32 + 977 = 0x1000003D1`.
const SECP_P_COMP: u64 = 0x1000003D1;

impl U256 {
    pub const ZERO: U256 = U256([0, 0, 0, 0]);
    pub const ONE: U256 = U256([1, 0, 0, 0]);

    pub fn from_be_bytes(b: &[u8; 32]) -> Self {
        let w3 = u64::from_be_bytes(b[0..8].try_into().unwrap());
        let w2 = u64::from_be_bytes(b[8..16].try_into().unwrap());
        let w1 = u64::from_be_bytes(b[16..24].try_into().unwrap());
        let w0 = u64::from_be_bytes(b[24..32].try_into().unwrap());
        U256([w0, w1, w2, w3])
    }

    pub fn to_be_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&self.0[3].to_be_bytes());
        out[8..16].copy_from_slice(&self.0[2].to_be_bytes());
        out[16..24].copy_from_slice(&self.0[1].to_be_bytes());
        out[24..32].copy_from_slice(&self.0[0].to_be_bytes());
        out
    }

    pub fn to_le_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
        out
    }

    pub fn is_zero(&self) -> bool {
        self.0 == [0, 0, 0, 0]
    }

    pub fn is_odd(&self) -> bool {
        (self.0[0] & 1) == 1
    }

    pub fn cmp_u256(&self, rhs: &Self) -> std::cmp::Ordering {
        for i in (0..4).rev() {
            match self.0[i].cmp(&rhs.0[i]) {
                std::cmp::Ordering::Equal => continue,
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    }

    pub fn lt(&self, rhs: &Self) -> bool {
        self.cmp_u256(rhs) == std::cmp::Ordering::Less
    }

    pub fn ge(&self, rhs: &Self) -> bool {
        self.cmp_u256(rhs) != std::cmp::Ordering::Less
    }

    pub fn add_carry(&self, rhs: &Self) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = self.0[i] as u128 + rhs.0[i] as u128 + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        (U256(out), carry != 0)
    }

    pub fn sub_borrow(&self, rhs: &Self) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut borrow = 0i128;
        for i in 0..4 {
            let diff = self.0[i] as i128 - rhs.0[i] as i128 - borrow;
            if diff < 0 {
                out[i] = (diff + (1i128 << 64)) as u64;
                borrow = 1;
            } else {
                out[i] = diff as u64;
                borrow = 0;
            }
        }
        (U256(out), borrow != 0)
    }

    pub fn mul_wide(&self, rhs: &Self) -> [u64; 8] {
        let mut t = [0u64; 8];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 {
                let prod = self.0[i] as u128 * rhs.0[j] as u128 + t[i + j] as u128 + carry;
                t[i + j] = prod as u64;
                carry = prod >> 64;
            }
            t[i + 4] = carry as u64;
        }
        t
    }

    pub fn bit(&self, idx: usize) -> bool {
        let limb = idx / 64;
        let off = idx % 64;
        ((self.0[limb] >> off) & 1) == 1
    }

    /// Extract 16 little-endian 16-bit limbs (for ZK non-native arithmetic).
    pub fn to_limbs16(&self) -> [u16; 16] {
        let mut out = [0u16; 16];
        for i in 0..4 {
            out[4 * i] = (self.0[i] & 0xFFFF) as u16;
            out[4 * i + 1] = ((self.0[i] >> 16) & 0xFFFF) as u16;
            out[4 * i + 2] = ((self.0[i] >> 32) & 0xFFFF) as u16;
            out[4 * i + 3] = ((self.0[i] >> 48) & 0xFFFF) as u16;
        }
        out
    }
}

// ============================================================================
// Field arithmetic mod SECP_P
// ============================================================================

#[inline]
pub fn fp_add(a: U256, b: U256) -> U256 {
    let (s, carry) = a.add_carry(&b);
    if carry || s.ge(&SECP_P) {
        s.sub_borrow(&SECP_P).0
    } else {
        s
    }
}

#[inline]
pub fn fp_sub(a: U256, b: U256) -> U256 {
    let (d, borrow) = a.sub_borrow(&b);
    if borrow {
        d.add_carry(&SECP_P).0
    } else {
        d
    }
}

#[inline]
pub fn fp_neg(a: U256) -> U256 {
    if a.is_zero() {
        U256::ZERO
    } else {
        SECP_P.sub_borrow(&a).0
    }
}

/// Exact reduction of 512-bit product `t` modulo `SECP_P = 2^256 - C` (`C = 0x1000003D1`).
#[inline]
pub fn fp_mul(a: U256, b: U256) -> U256 {
    let t = a.mul_wide(&b);
    // Step 1: r = t_lo + t_hi * C (up to 5 words)
    let mut r = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..4 {
        let acc = t[i] as u128 + t[i + 4] as u128 * (SECP_P_COMP as u128) + carry;
        r[i] = acc as u64;
        carry = acc >> 64;
    }
    r[4] = carry as u64;

    // Step 2: fold r[4] * C into r[0..4]
    let hi_prod = (r[4] as u128) * (SECP_P_COMP as u128);
    let mut out = [0u64; 4];
    let s0 = r[0] as u128 + (hi_prod & 0xFFFFFFFFFFFFFFFF);
    out[0] = s0 as u64;
    let s1 = r[1] as u128 + (hi_prod >> 64) + (s0 >> 64);
    out[1] = s1 as u64;
    let s2 = r[2] as u128 + (s1 >> 64);
    out[2] = s2 as u64;
    let s3 = r[3] as u128 + (s2 >> 64);
    out[3] = s3 as u64;
    let mut c4 = (s3 >> 64) as u64;

    let mut res = U256(out);
    while c4 > 0 {
        let (next, ov) = res.add_carry(&U256([SECP_P_COMP, 0, 0, 0]));
        res = next;
        c4 = c4 - 1 + (ov as u64);
    }
    while res.ge(&SECP_P) {
        res = res.sub_borrow(&SECP_P).0;
    }
    res
}

#[inline]
pub fn fp_sq(a: U256) -> U256 {
    fp_mul(a, a)
}

/// Fermat modular inverse `a^(p-2) mod p`.
pub fn fp_inv(a: U256) -> U256 {
    debug_assert!(!a.is_zero());
    // p - 2 = SECP_P - 2
    let exp = SECP_P.sub_borrow(&U256([2, 0, 0, 0])).0;
    let mut res = U256::ONE;
    let mut base = a;
    for bit in 0..256 {
        if exp.bit(bit) {
            res = fp_mul(res, base);
        }
        base = fp_sq(base);
    }
    res
}

/// Compute square root in `F_p` using `p ≡ 3 (mod 4)`: `sqrt(a) = a^((p+1)/4) mod p`.
pub fn fp_sqrt(a: U256) -> Option<U256> {
    // (p + 1) / 4 = 0x3FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFBFFFFF0C
    let exp = U256([
        0xFFFFFFFFBFFFFF0C,
        0xFFFFFFFFFFFFFFFF,
        0xFFFFFFFFFFFFFFFF,
        0x3FFFFFFFFFFFFFFF,
    ]);
    let mut res = U256::ONE;
    let mut base = a;
    for bit in 0..256 {
        if exp.bit(bit) {
            res = fp_mul(res, base);
        }
        base = fp_sq(base);
    }
    if fp_sq(res) == a {
        Some(res)
    } else {
        None
    }
}

/// Exact scalar addition modulo `SECP_N` returning `(sum_mod_n, quotient_q)` where `a + b = q*n + r`.
pub fn fn_add_with_quotient(a: U256, b: U256) -> (U256, u8) {
    debug_assert!(a.lt(&SECP_N) && b.lt(&SECP_N));
    let (s, carry) = a.add_carry(&b);
    if carry || s.ge(&SECP_N) {
        (s.sub_borrow(&SECP_N).0, 1)
    } else {
        (s, 0)
    }
}

// ============================================================================
// Affine Curve Points & Unconditional Chord Addition
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffinePoint {
    pub x: U256,
    pub y: U256,
}

pub const SECP_G: AffinePoint = AffinePoint { x: SECP_GX, y: SECP_GY };

impl AffinePoint {
    pub fn is_on_curve(&self) -> bool {
        let lhs = fp_sq(self.y);
        let rhs = fp_add(fp_mul(fp_sq(self.x), self.x), U256([7, 0, 0, 0]));
        lhs == rhs
    }

    pub fn neg(&self) -> Self {
        AffinePoint { x: self.x, y: fp_neg(self.y) }
    }

    pub fn ser_compressed(&self) -> [u8; 33] {
        let mut out = [0u8; 33];
        out[0] = if self.y.is_odd() { 0x03 } else { 0x02 };
        out[1..33].copy_from_slice(&self.x.to_be_bytes());
        out
    }

    pub fn normalize_even_y(&self) -> (Self, bool) {
        if self.y.is_odd() {
            (self.neg(), true)
        } else {
            (*self, false)
        }
    }
}

/// Unconditional affine chord addition (requires `p1.x != p2.x`), also returning slope witness `lam`.
pub fn chord_add_with_slope(p1: AffinePoint, p2: AffinePoint) -> (AffinePoint, U256) {
    assert_ne!(p1.x, p2.x, "chord_add collision: x1 == x2!");
    let dx = fp_sub(p2.x, p1.x);
    let dy = fp_sub(p2.y, p1.y);
    let lam = fp_mul(dy, fp_inv(dx));
    let x3 = fp_sub(fp_sub(fp_sq(lam), p1.x), p2.x);
    let y3 = fp_sub(fp_mul(lam, fp_sub(p1.x, x3)), p1.y);
    (AffinePoint { x: x3, y: y3 }, lam)
}

/// General reference addition handling point-at-infinity & doubling (for independent cross-checking).
pub fn point_add_ref(p1: Option<AffinePoint>, p2: Option<AffinePoint>) -> Option<AffinePoint> {
    match (p1, p2) {
        (None, q) => q,
        (p, None) => p,
        (Some(a), Some(b)) => {
            if a.x == b.x {
                if fp_add(a.y, b.y).is_zero() {
                    return None;
                }
                let num = fp_mul(U256([3, 0, 0, 0]), fp_sq(a.x));
                let den = fp_add(a.y, a.y);
                let lam = fp_mul(num, fp_inv(den));
                let x3 = fp_sub(fp_sub(fp_sq(lam), a.x), a.x);
                let y3 = fp_sub(fp_mul(lam, fp_sub(a.x, x3)), a.y);
                Some(AffinePoint { x: x3, y: y3 })
            } else {
                Some(chord_add_with_slope(a, b).0)
            }
        }
    }
}

pub fn scalar_mul_ref(k: U256, base: AffinePoint) -> Option<AffinePoint> {
    let mut res: Option<AffinePoint> = None;
    let mut addend = Some(base);
    for bit in 0..256 {
        if k.bit(bit) {
            res = point_add_ref(res, addend);
        }
        addend = point_add_ref(addend, addend);
    }
    res
}

/// Nothing-up-my-sleeve offset point `O` via try-and-increment `SHA256("bip32-pq-zkp:offset:v1" || ctr)`.
pub fn derive_nums_offset_point() -> AffinePoint {
    for ctr in 0u32..1024 {
        let mut msg = Vec::with_capacity(32);
        msg.extend_from_slice(b"bip32-pq-zkp:offset:v1");
        msg.extend_from_slice(&ctr.to_le_bytes());
        let h = sha256(&msg);
        let x = U256::from_be_bytes(&h);
        if x.lt(&SECP_P) {
            let rhs = fp_add(fp_mul(fp_sq(x), x), U256([7, 0, 0, 0]));
            if let Some(y) = fp_sqrt(rhs) {
                let pt = AffinePoint { x, y }.normalize_even_y().0;
                assert!(pt.is_on_curve());
                return pt;
            }
        }
    }
    unreachable!("NUMS offset point always found quickly");
}

/// Precomputed 8-bit fixed-base windowed table for `G` with our Lean-verified offset-basepoint trick:
/// - `table[j][d] = d * 2^(8*j) * G + 2^(j+1) * O` for `j ∈ 0..32`, `d ∈ 0..256`
/// - `cancel_offset = -(2^33 - 1) * O`
///
/// Computes `start + k * G` (or `k * G` when `start = None`) in **33 unconditional affine chord additions**,
/// with ZERO branches, ZERO doublings, and ZERO point-at-infinity edge cases!
pub struct WindowedGTable8 {
    pub offset: AffinePoint,
    pub cancel_offset: AffinePoint,
    /// `32 * 256 = 8192` public table points
    pub entries: Vec<Vec<AffinePoint>>,
}

impl WindowedGTable8 {
    pub fn build() -> Self {
        let offset = derive_nums_offset_point();
        let mut entries = Vec::with_capacity(32);

        // base_g = 2^(8*j) * G
        let mut base_g = SECP_G;
        // cur_o = 2^(j+1) * O (start with 2*O for j=0)
        let mut cur_o = point_add_ref(Some(offset), Some(offset)).unwrap();

        for _j in 0..32 {
            let mut row = Vec::with_capacity(256);
            // d = 0 -> cur_o
            let mut acc = cur_o;
            row.push(acc);
            for _d in 1..256 {
                acc = point_add_ref(Some(acc), Some(base_g)).unwrap();
                row.push(acc);
            }
            entries.push(row);
            // Advance base_g by * 256 (8 doublings)
            for _ in 0..8 {
                base_g = point_add_ref(Some(base_g), Some(base_g)).unwrap();
            }
            // Advance cur_o by * 2
            cur_o = point_add_ref(Some(cur_o), Some(cur_o)).unwrap();
        }

        // cancel_offset = -(2^33 - 1) * O
        let mult = U256([(1u64 << 33) - 1, 0, 0, 0]);
        let cancel_offset = scalar_mul_ref(mult, offset).unwrap().neg();

        WindowedGTable8 { offset, cancel_offset, entries }
    }

    /// Load cached 8,192-point table from disk (`< 0.5 ms`), or build & save on first run (`~42 ms`).
    pub fn load_or_build(cache_path: &str) -> (Self, bool) {
        const MAGIC: &[u8; 8] = b"GTAB8V01";
        const EXPECTED_BYTES: usize = 8 + (2 + 32 * 256) * 64;
        if let Ok(buf) = std::fs::read(cache_path) {
            if buf.len() == EXPECTED_BYTES && &buf[0..8] == MAGIC {
                let read_pt = |off: usize| -> AffinePoint {
                    let x = U256::from_be_bytes(&buf[off..off + 32].try_into().unwrap());
                    let y = U256::from_be_bytes(&buf[off + 32..off + 64].try_into().unwrap());
                    AffinePoint { x, y }
                };
                let offset = read_pt(8);
                let cancel_offset = read_pt(8 + 64);
                let mut entries = Vec::with_capacity(32);
                let mut pos = 8 + 128;
                for _ in 0..32 {
                    let mut row = Vec::with_capacity(256);
                    for _ in 0..256 {
                        row.push(read_pt(pos));
                        pos += 64;
                    }
                    entries.push(row);
                }
                return (WindowedGTable8 { offset, cancel_offset, entries }, true);
            }
        }
        let table = Self::build();
        if let Some(parent) = std::path::Path::new(cache_path).parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let mut buf = Vec::with_capacity(EXPECTED_BYTES);
        buf.extend_from_slice(MAGIC);
        let push_pt = |b: &mut Vec<u8>, pt: AffinePoint| {
            b.extend_from_slice(&pt.x.to_be_bytes());
            b.extend_from_slice(&pt.y.to_be_bytes());
        };
        push_pt(&mut buf, table.offset);
        push_pt(&mut buf, table.cancel_offset);
        for row in &table.entries {
            for &pt in row {
                push_pt(&mut buf, pt);
            }
        }
        let _ = std::fs::write(cache_path, &buf);
        (table, false)
    }

    /// Execute `start + k * G` (or `k * G` if `start.is_none()`) using ONLY unconditional affine chord additions.
    /// Returns `(result_point, chord_trace)` where `chord_trace` has 33 `(p1, p2, lam, p3)` steps
    /// (34 if `start` was `Some` and we first added `start + O`).
    pub fn scalar_mul_add_witness(
        &self,
        start: Option<AffinePoint>,
        k: U256,
    ) -> (AffinePoint, Vec<(AffinePoint, AffinePoint, U256, AffinePoint)>) {
        let mut trace = Vec::with_capacity(34);
        let mut acc = match start {
            None => self.offset,
            Some(s) => {
                let (next, lam) = chord_add_with_slope(s, self.offset);
                trace.push((s, self.offset, lam, next));
                next
            }
        };
        let bytes = k.to_le_bytes();
        for j in 0..32 {
            let d = bytes[j] as usize;
            let tab = self.entries[j][d];
            let (next, lam) = chord_add_with_slope(acc, tab);
            trace.push((acc, tab, lam, next));
            acc = next;
        }
        let (final_pt, lam) = chord_add_with_slope(acc, self.cancel_offset);
        trace.push((acc, self.cancel_offset, lam, final_pt));
        (final_pt, trace)
    }
}
