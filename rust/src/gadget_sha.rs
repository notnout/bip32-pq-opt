//! Ultra-Compact Cryptographically Sound Fused Sparse-Base4 SHA-512 & SHA-256 R1CS + LogUp Gadgets!
//!
//! Optimizations over naive Sparse Base-4 (all Lean-verifiable in `Bip32PqLean.SparseBase4`):
//! - **Zero-waste split unpack tables** (eliminates ~83,000 unused dummy witness variables!):
//!   - `T_xor8` (`65,536` rows, 2 cols `[S, xor8]`): 1 var/byte for all 3-way XORs (`s0, s1, S0, S1`)
//!   - `T_and8` (`6,561` rows = `3^8`, 2 cols `[S2, and8]`): 1 var/byte for `e & f` and `(~e) & g` in `Ch`
//!   - `T_maj4` (`256` rows, 2 cols `[S4, maj4]`): 4-bit nibble unpack for `Maj(a,b,c)` via linear `S_hi=(S-S_lo)/256`
//!   - `T_hmac_xor` (`256` rows, 3 cols `[b, b^0x36, b^0x5c]`): computes BOTH HMAC pads in 1 lookup!
//! - **Zero-`lo_s` fused rotation tables** (`sp_lo_s(b) = sp(b) - 4^s * hi_s(b)` is pure linear!)
//! - **Role-specific `W` tables** (`W[0]` unrotated, `W[1..14]` s0-only, `W[65..78]` s1-only)
//! - **Compile-time constant word & IV propagation** (zero witness vars/lookups for padding, lengths, IVs, and HMAC pads!)
//! - **24-bit multi-operand modular additions** (`24 + 24 + 16` = only 3 carries per 64-bit add, 21x safety margin mod `KOALA_P`!)

use crate::gadget_secp256k1::enforce_byte;
use crate::koala::Fp;
use crate::r1cs::{ConstraintSystem, LinearComb, LookupTable, Var};

pub type Word64Bytes = [Var; 8]; // Little-endian 8 bytes (`b[0]` = LSB, `b[7]` = MSB)
pub type Word32Bytes = [Var; 4]; // Little-endian 4 bytes (`b[0]` = LSB, `b[3]` = MSB)

#[derive(Clone, Copy, Debug)]
pub struct ShaTableIds {
    pub id_byte: u32,
    pub id_u3: u32,
    pub id_xor8: u32,
    pub id_and8: u32,
    pub id_maj4: u32,
    pub id_hmac_xor: u32,
    pub id_sha512_a: u32,
    pub id_sha512_e: u32,
    pub id_sha512_w_s0: u32,
    pub id_sha512_w_s0_hi: u32,
    pub id_sha512_w_s1: u32,
    pub id_sha512_w_both: u32,
    pub id_sha512_w_both_hi: u32,
    pub id_sha256_all: u32,
}

#[derive(Clone, Copy)]
enum ByteInput {
    Const(u8),
    Dyn(Var),
}

#[inline]
pub fn sp8_u32(b: u32) -> u32 {
    let mut s = 0u32;
    for bit in 0..8 {
        if ((b >> bit) & 1) == 1 {
            s += 1u32 << (2 * bit);
        }
    }
    s
}

#[inline]
fn sp_hi(b: u32, s: u32) -> u32 {
    sp8_u32(b >> s)
}

#[inline]
fn unpack8_xor(s: u32) -> u32 {
    let mut x = 0u32;
    for bit in 0..8 {
        x |= ((s >> (2 * bit)) & 1) << bit;
    }
    x
}

#[inline]
fn unpack8_and(s: u32) -> u32 {
    let mut m = 0u32;
    for bit in 0..8 {
        let d = (s >> (2 * bit)) & 3;
        debug_assert!(d <= 2);
        m |= ((d >> 1) & 1) << bit;
    }
    m
}

#[inline]
fn unpack4_maj(s: u32) -> u32 {
    let mut m = 0u32;
    for bit in 0..4 {
        let d = (s >> (2 * bit)) & 3;
        m |= ((d >> 1) & 1) << bit;
    }
    m
}

/// Register all SHA-512 / SHA-256 Sparse-Base4 lookup tables (`id_byte` must already be registered).
pub fn register_sha_tables(cs: &mut ConstraintSystem, id_byte: u32) -> ShaTableIds {
    // 0. T_u3 (8 rows, 1 col `[0..7]`): Lean-verified tight carry bound for 24-bit SHA-512 modular adds
    //    (`(2^24 - 1) + 7 * 2^24 = 134,217,727 << KOALA_P = 2,130,706,433` — prevents `c=127` wrap-around!)
    let u3_rows: Vec<Vec<Fp>> = (0u32..8).map(|c| vec![Fp::new(c)]).collect();
    let id_u3 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_u3, "T_u3", u3_rows));

    // 1. T_xor8 (65,536 rows, 2 cols): [S, xor8]
    let mut xor8_rows = Vec::with_capacity(65536);
    for s in 0u32..65536 {
        xor8_rows.push(vec![Fp::new(s), Fp::new(unpack8_xor(s))]);
    }
    let id_xor8 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_xor8, "T_xor8", xor8_rows));

    // 2. T_and8 (3^8 = 6,561 rows, 2 cols): [S_2way, and8] for base-4 digits in {0, 1, 2}
    let mut and8_rows = Vec::with_capacity(6561);
    for idx in 0u32..6561 {
        let mut tmp = idx;
        let mut s = 0u32;
        let mut a = 0u32;
        for bit in 0..8 {
            let d = tmp % 3;
            tmp /= 3;
            s |= d << (2 * bit);
            if d == 2 {
                a |= 1u32 << bit;
            }
        }
        and8_rows.push(vec![Fp::new(s), Fp::new(a)]);
    }
    let id_and8 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_and8, "T_and8", and8_rows));

    // 3. T_maj4 (256 rows, 2 cols): [S4, maj4]
    let mut maj4_rows = Vec::with_capacity(256);
    for s in 0u32..256 {
        maj4_rows.push(vec![Fp::new(s), Fp::new(unpack4_maj(s))]);
    }
    let id_maj4 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_maj4, "T_maj4", maj4_rows));

    // 4. T_hmac_xor (256 rows, 3 cols): [b, b ^ 0x36, b ^ 0x5c]
    let mut hmac_rows = Vec::with_capacity(256);
    for b in 0u32..256 {
        hmac_rows.push(vec![Fp::new(b), Fp::new(b ^ 0x36), Fp::new(b ^ 0x5c)]);
    }
    let id_hmac_xor = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_hmac_xor, "T_hmac_xor", hmac_rows));

    // 5. T_sha512_a (256 rows): [b, sp, hi4, h27 = hi2 + hi7]
    //    Fuses ROTR(34) and ROTR(39) (both byte-shift q = 4), saving 1 witness var/byte (~14k vars)!
    let rows_a: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| {
            vec![
                Fp::new(b),
                Fp::new(sp8_u32(b)),
                Fp::new(sp_hi(b, 4)),
                Fp::new(sp_hi(b, 2) + sp_hi(b, 7)),
            ]
        })
        .collect();
    let id_sha512_a = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_a, "T_sha512_a", rows_a));

    // 6. T_sha512_e (256 rows): [b, sp, hi1, hi2, hi6]
    let rows_e: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| vec![Fp::new(b), Fp::new(sp8_u32(b)), Fp::new(sp_hi(b, 1)), Fp::new(sp_hi(b, 2)), Fp::new(sp_hi(b, 6))])
        .collect();
    let id_sha512_e = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_e, "T_sha512_e", rows_e));

    // 7. T_sha512_w_s0 (256 rows): [b, sp, hi1, hi7] (byte 0 of W[1..14] — ROTR1 wraps while SHR7 drops)
    let rows_w_s0: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| vec![Fp::new(b), Fp::new(sp8_u32(b)), Fp::new(sp_hi(b, 1)), Fp::new(sp_hi(b, 7))])
        .collect();
    let id_sha512_w_s0 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_w_s0, "T_sha512_w_s0", rows_w_s0));

    // 7b. T_sha512_w_s0_hi (256 rows): [b, sp, h17 = hi1 + hi7] (bytes 1..7 of W[1..14] — fuses ROTR1 + SHR7!)
    let rows_w_s0_hi: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| vec![Fp::new(b), Fp::new(sp8_u32(b)), Fp::new(sp_hi(b, 1) + sp_hi(b, 7))])
        .collect();
    let id_sha512_w_s0_hi = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_w_s0_hi, "T_sha512_w_s0_hi", rows_w_s0_hi));

    // 8. T_sha512_w_s1 (256 rows): [b, sp, hi3, hi5, hi6] (for W[65..78] — only used in s1!)
    let rows_w_s1: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| vec![Fp::new(b), Fp::new(sp8_u32(b)), Fp::new(sp_hi(b, 3)), Fp::new(sp_hi(b, 5)), Fp::new(sp_hi(b, 6))])
        .collect();
    let id_sha512_w_s1 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_w_s1, "T_sha512_w_s1", rows_w_s1));

    // 9. T_sha512_w_both (256 rows): [b, sp, hi1, hi3, hi5, hi6, hi7] (byte 0 of W[14..65])
    let rows_w_both: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| {
            vec![
                Fp::new(b), Fp::new(sp8_u32(b)),
                Fp::new(sp_hi(b, 1)), Fp::new(sp_hi(b, 3)),
                Fp::new(sp_hi(b, 5)), Fp::new(sp_hi(b, 6)), Fp::new(sp_hi(b, 7)),
            ]
        })
        .collect();
    let id_sha512_w_both = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_w_both, "T_sha512_w_both", rows_w_both));

    // 9b. T_sha512_w_both_hi (256 rows): [b, sp, h17 = hi1 + hi7, hi3, hi5, hi6] (bytes 1..7 of W[14..65])
    let rows_w_both_hi: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| {
            vec![
                Fp::new(b), Fp::new(sp8_u32(b)),
                Fp::new(sp_hi(b, 1) + sp_hi(b, 7)),
                Fp::new(sp_hi(b, 3)), Fp::new(sp_hi(b, 5)), Fp::new(sp_hi(b, 6)),
            ]
        })
        .collect();
    let id_sha512_w_both_hi = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha512_w_both_hi, "T_sha512_w_both_hi", rows_w_both_hi));

    // 10. T_sha256_all (256 rows): [b, sp, hi1, hi2, hi3, hi5, hi6, hi7]
    let rows_256: Vec<Vec<Fp>> = (0u32..256)
        .map(|b| {
            vec![
                Fp::new(b), Fp::new(sp8_u32(b)),
                Fp::new(sp_hi(b, 1)), Fp::new(sp_hi(b, 2)), Fp::new(sp_hi(b, 3)),
                Fp::new(sp_hi(b, 5)), Fp::new(sp_hi(b, 6)), Fp::new(sp_hi(b, 7)),
            ]
        })
        .collect();
    let id_sha256_all = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(id_sha256_all, "T_sha256_all", rows_256));

    ShaTableIds {
        id_byte,
        id_u3,
        id_xor8,
        id_and8,
        id_maj4,
        id_hmac_xor,
        id_sha512_a,
        id_sha512_e,
        id_sha512_w_s0,
        id_sha512_w_s0_hi,
        id_sha512_w_s1,
        id_sha512_w_both,
        id_sha512_w_both_hi,
        id_sha256_all,
    }
}

/// Compose rotated sparse-4 word `ROTR(word, r)` (`r = 8*q + s`) linearly using ONLY `sp` and `hi_s`!
/// Exact identity: `sp_lo_s(b) = sp(b) - 4^s * hi_s(b)` -> ZERO `lo_s` witness variables!
fn rotr_sparse_lcs<const N: usize>(sp: &[Var; N], hi_s: &[Var; N], r: usize) -> [LinearComb; N] {
    let q = r / 8;
    let s = r % 8;
    std::array::from_fn(|i| {
        if s == 0 {
            LinearComb::var(sp[(i + q) % N])
        } else {
            let mut lc = LinearComb::var(hi_s[(i + q) % N]);
            let shift_mult = Fp::new(1u32 << (2 * (8 - s))); // 4^(8-s)
            let next_idx = (i + q + 1) % N;
            lc.add_term(sp[next_idx], shift_mult);
            lc.add_term(hi_s[next_idx], -Fp::new(65536)); // 4^8 = 65536
            lc
        }
    })
}

/// Compose logical right-shifted sparse-4 word `SHR(word, r)` (`r = 8*q + s`) linearly using ONLY `sp` and `hi_s`!
fn shr_sparse_lcs<const N: usize>(sp: &[Var; N], hi_s: &[Var; N], r: usize) -> [LinearComb; N] {
    let q = r / 8;
    let s = r % 8;
    std::array::from_fn(|i| {
        if s == 0 {
            if i + q < N { LinearComb::var(sp[i + q]) } else { LinearComb::zero() }
        } else {
            let mut lc = LinearComb::zero();
            if i + q < N {
                lc.add_term(hi_s[i + q], Fp::ONE);
            }
            if i + q + 1 < N {
                let shift_mult = Fp::new(1u32 << (2 * (8 - s)));
                lc.add_term(sp[i + q + 1], shift_mult);
                lc.add_term(hi_s[i + q + 1], -Fp::new(65536));
            }
            lc
        }
    })
}

/// Unpack `N` sparse-4 sums `S[i] ∈ [0..65535]` via `T_xor8` -> ONLY `xor_bytes` (1 var/byte, ZERO wasted maj var!).
fn unpack_xor8_word<const N: usize>(
    cs: &mut ConstraintSystem,
    id_xor8: u32,
    s_lcs: &[LinearComb; N],
) -> [LinearComb; N] {
    std::array::from_fn(|i| {
        let s_val = s_lcs[i].eval(&cs.z).0;
        debug_assert!(s_val < 65536, "xor8 sparse sum out of range: {}", s_val);
        let xv = unpack8_xor(s_val);
        let x_var = cs.alloc_witness(Fp::new(xv));
        cs.add_lookup(id_xor8, vec![s_lcs[i].clone(), LinearComb::var(x_var)]);
        LinearComb::var(x_var)
    })
}

/// Unpack `N` 2-way sparse-4 sums `S[i]` (digits in `{0,1,2}`) via `T_and8` -> ONLY `and_bytes` (1 var/byte!).
fn unpack_and8_word<const N: usize>(
    cs: &mut ConstraintSystem,
    id_and8: u32,
    s_lcs: &[LinearComb; N],
) -> [Var; N] {
    std::array::from_fn(|i| {
        let s_val = s_lcs[i].eval(&cs.z).0;
        let av = unpack8_and(s_val);
        let a_var = cs.alloc_witness(Fp::new(av));
        cs.add_lookup(id_and8, vec![s_lcs[i].clone(), LinearComb::var(a_var)]);
        a_var
    })
}

/// Unpack `N` sparse-4 sums `S[i] ∈ [0..65535]` for `Maj(a, b, c)` via 256-row `T_maj4`!
/// Splits `S = s_lo + 256 * s_hi` with linear `s_hi = (S - s_lo) * INV_256` (ZERO R1CS constraints!).
fn unpack_maj4_word<const N: usize>(
    cs: &mut ConstraintSystem,
    id_maj4: u32,
    s_lcs: &[LinearComb; N],
) -> [LinearComb; N] {
    let inv256 = Fp::new(256).inv();
    std::array::from_fn(|i| {
        let s_val = s_lcs[i].eval(&cs.z).0;
        debug_assert!(s_val < 65536, "maj4 sparse sum out of range: {}", s_val);
        let s_lo_val = s_val & 0xFF;
        let s_hi_val = s_val >> 8;
        let m_lo_val = unpack4_maj(s_lo_val);
        let m_hi_val = unpack4_maj(s_hi_val);

        let s_lo_v = cs.alloc_witness(Fp::new(s_lo_val));
        let m_lo_v = cs.alloc_witness(Fp::new(m_lo_val));
        let m_hi_v = cs.alloc_witness(Fp::new(m_hi_val));

        // 1. (s_lo, m_lo) ∈ T_maj4 -> proves s_lo ∈ [0..255] & m_lo = maj4(s_lo)
        cs.add_lookup(id_maj4, vec![LinearComb::var(s_lo_v), LinearComb::var(m_lo_v)]);

        // 2. ((S - s_lo) * INV_256, m_hi) ∈ T_maj4 -> proves s_hi ∈ [0..255] & S == s_lo + 256*s_hi over ℤ!
        let mut s_hi_lc = LinearComb::zero();
        s_hi_lc.add_lc(&s_lcs[i], inv256);
        s_hi_lc.add_term(s_lo_v, -inv256);
        cs.add_lookup(id_maj4, vec![s_hi_lc, LinearComb::var(m_hi_v)]);

        // Recombined byte `maj8 = m_lo + 16 * m_hi` is PURE LINEAR!
        let mut byte_lc = LinearComb::var(m_lo_v);
        byte_lc.add_term(m_hi_v, Fp::new(16));
        byte_lc
    })
}

/// Compute `Ch(e, f, g) = (e & f) + ((~e) & g)` via `T_and8` (`6,561` rows, 1 var/lookup!).
fn gadget_ch_sparse_lcs<const N: usize>(
    cs: &mut ConstraintSystem,
    id_and8: u32,
    sp_e: &[LinearComb; N],
    sp_f: &[LinearComb; N],
    sp_g: &[LinearComb; N],
) -> [LinearComb; N] {
    let s_ef: [LinearComb; N] = std::array::from_fn(|i| {
        let mut lc = sp_e[i].clone();
        lc.add_lc(&sp_f[i], Fp::ONE);
        lc
    });
    let s_neg_eg: [LinearComb; N] = std::array::from_fn(|i| {
        let mut lc = LinearComb::constant(Fp::new(21845));
        lc.add_lc(&sp_e[i], -Fp::ONE);
        lc.add_lc(&sp_g[i], Fp::ONE);
        lc
    });
    let ef_and = unpack_and8_word(cs, id_and8, &s_ef);
    let neg_eg_and = unpack_and8_word(cs, id_and8, &s_neg_eg);
    std::array::from_fn(|i| {
        let mut lc = LinearComb::var(ef_and[i]);
        lc.add_term(neg_eg_and[i], Fp::ONE);
        lc
    })
}

/// Multi-operand 64-bit modular addition `out = (const_k + sum_t ops[t]) mod 2^64`
/// checked in **3 limbs: `24 + 24 + 16` bits** (ONLY 3 carries instead of 4!).
/// Tight carry check `c ∈ [0..7]` via 8-row `T_u3`: Lean-proven `max RHS = 8*2^24 - 1 << KOALA_P`!
fn enforce_add_mod64(
    cs: &mut ConstraintSystem,
    id_u3: u32,
    ops: &[&[LinearComb; 8]],
    const_k: u64,
    out_bytes: &Word64Bytes,
) {
    // Limb 0: bytes [0, 1, 2] (24 bits), Limb 1: bytes [3, 4, 5] (24 bits), Limb 2: bytes [6, 7] (16 bits)
    const SPEC: [(usize, usize, u32); 3] = [(0, 3, 24), (3, 3, 24), (6, 2, 16)];
    let mut prev_c: Option<Var> = None;
    let mut c_val = 0u64;
    let mut bit_off = 0u32;

    for &(b_start, b_cnt, bits) in &SPEC {
        let mask = (1u64 << bits) - 1;
        let k_limb = (const_k >> bit_off) & mask;
        let mut lhs_val = k_limb + c_val;
        let mut lhs_lc = LinearComb::constant(Fp::new(k_limb as u32));
        if let Some(cv) = prev_c {
            lhs_lc.add_term(cv, Fp::ONE);
        }
        for op in ops {
            for k in 0..b_cnt {
                let shift_mul = 1u64 << (8 * k);
                let v = op[b_start + k].eval(&cs.z).0 as u64;
                lhs_val += v * shift_mul;
                lhs_lc.add_lc(&op[b_start + k], Fp::new(shift_mul as u32));
            }
        }

        let mut out_limb_val = 0u64;
        let mut rhs_lc = LinearComb::zero();
        for k in 0..b_cnt {
            let shift_mul = 1u64 << (8 * k);
            out_limb_val += (cs.z[out_bytes[b_start + k]].0 as u64) * shift_mul;
            rhs_lc.add_term(out_bytes[b_start + k], Fp::new(shift_mul as u32));
        }
        assert_eq!(out_limb_val, lhs_val & mask, "add_mod64 24-bit limb mismatch!");
        let next_c = lhs_val >> bits;
        assert!(next_c < 8, "add_mod64 carry {} >= 8!", next_c);
        let c_var = cs.alloc_witness(Fp::new(next_c as u32));
        cs.add_lookup(id_u3, vec![LinearComb::var(c_var)]);
        rhs_lc.add_term(c_var, Fp::new(1u32 << bits));
        cs.enforce_eq(lhs_lc, rhs_lc);

        prev_c = Some(c_var);
        c_val = next_c;
        bit_off += bits;
    }
}

/// Multi-operand 32-bit modular addition `out = (const_k + sum_t ops[t]) mod 2^32` in 2 × 16-bit limbs.
fn enforce_add_mod32(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    ops: &[&[LinearComb; 4]],
    const_k: u32,
    out_bytes: &Word32Bytes,
) {
    let mut prev_c: Option<Var> = None;
    let mut c_val = 0u64;
    for limb in 0..2usize {
        let b_lo = 2 * limb;
        let b_hi = 2 * limb + 1;
        let k_limb = ((const_k >> (16 * limb)) & 0xFFFF) as u64;

        let mut lhs_val = k_limb + c_val;
        let mut lhs_lc = LinearComb::constant(Fp::new(k_limb as u32));
        if let Some(cv) = prev_c {
            lhs_lc.add_term(cv, Fp::ONE);
        }
        for op in ops {
            let v_lo = op[b_lo].eval(&cs.z).0 as u64;
            let v_hi = op[b_hi].eval(&cs.z).0 as u64;
            lhs_val += v_lo + 256 * v_hi;
            lhs_lc.add_lc(&op[b_lo], Fp::ONE);
            lhs_lc.add_lc(&op[b_hi], Fp::new(256));
        }

        let out_limb_val = (cs.z[out_bytes[b_lo]].0 as u64) + 256 * (cs.z[out_bytes[b_hi]].0 as u64);
        assert_eq!(out_limb_val, lhs_val & 0xFFFF, "add_mod32 limb {} mismatch", limb);
        let next_c = lhs_val >> 16;
        assert!(next_c < 256);
        let c_var = cs.alloc_witness(Fp::new(next_c as u32));
        enforce_byte(cs, id_byte, c_var);

        let mut rhs_lc = LinearComb::var(out_bytes[b_lo]);
        rhs_lc.add_term(out_bytes[b_hi], Fp::new(256));
        rhs_lc.add_term(c_var, Fp::new(65536));
        cs.enforce_eq(lhs_lc, rhs_lc);

        prev_c = Some(c_var);
        c_val = next_c;
    }
}

fn word64_to_lcs(w: &Word64Bytes) -> [LinearComb; 8] {
    std::array::from_fn(|i| LinearComb::var(w[i]))
}

fn word32_to_lcs(w: &Word32Bytes) -> [LinearComb; 4] {
    std::array::from_fn(|i| LinearComb::var(w[i]))
}

fn const_u64_to_lcs(val: u64) -> [LinearComb; 8] {
    std::array::from_fn(|i| LinearComb::constant(Fp::new(((val >> (8 * i)) & 0xFF) as u32)))
}

fn eval_lcs64(cs: &ConstraintSystem, lcs: &[LinearComb; 8]) -> u64 {
    let mut out = 0u64;
    for i in 0..8 {
        out |= (lcs[i].eval(&cs.z).0 as u64) << (8 * i);
    }
    out
}

pub fn eval_word64(cs: &ConstraintSystem, w: &Word64Bytes) -> u64 {
    let mut out = 0u64;
    for i in 0..8 {
        out |= (cs.z[w[i]].0 as u64) << (8 * i);
    }
    out
}

pub fn eval_word32(cs: &ConstraintSystem, w: &Word32Bytes) -> u32 {
    let mut out = 0u32;
    for i in 0..4 {
        out |= (cs.z[w[i]].0) << (8 * i);
    }
    out
}

pub fn alloc_const_word32(cs: &mut ConstraintSystem, val: u32) -> Word32Bytes {
    std::array::from_fn(|i| {
        let b = (val >> (8 * i)) & 0xFF;
        let v = cs.alloc_witness(Fp::new(b));
        cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(b)));
        v
    })
}

// ============================================================================
// SHA-512 Compression Gadget (FIPS 180-4, 80 rounds, Const-Propagated Sparse4!)
// ============================================================================

pub const SHA512_IV: [u64; 8] = [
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

#[derive(Clone, Copy)]
enum StateIn64 {
    Const(u64),
    Dyn(Word64Bytes),
}

#[derive(Clone, Copy)]
enum Sha512WordA {
    Const(u64),
    Dyn { bytes: Word64Bytes, sp: [Var; 8], hi4: [Var; 8], h27: [Var; 8] },
    DynPlain(Word64Bytes),
}

#[derive(Clone, Copy)]
enum Sha512WordE {
    Const(u64),
    Dyn { bytes: Word64Bytes, sp: [Var; 8], hi1: [Var; 8], hi2: [Var; 8], hi6: [Var; 8] },
    DynPlain(Word64Bytes),
}

#[derive(Clone, Copy)]
enum Sha512WordW {
    Const(u64),
    Plain(Word64Bytes),
    S0Only { bytes: Word64Bytes, sp: [Var; 8], hi1_0: Var, hi7_0: Var, h17_hi: [Var; 7] },
    S1Only { bytes: Word64Bytes, sp: [Var; 8], hi3: [Var; 8], hi5: [Var; 8], hi6: [Var; 8] },
    Both {
        bytes: Word64Bytes,
        sp: [Var; 8],
        hi1_0: Var,
        hi7_0: Var,
        h17_hi: [Var; 7],
        hi3: [Var; 8],
        hi5: [Var; 8],
        hi6: [Var; 8],
    },
}

impl Sha512WordA {
    fn to_state_in(self) -> StateIn64 {
        match self {
            Sha512WordA::Const(v) => StateIn64::Const(v),
            Sha512WordA::Dyn { bytes, .. } | Sha512WordA::DynPlain(bytes) => StateIn64::Dyn(bytes),
        }
    }
    fn sp_lcs(&self) -> [LinearComb; 8] {
        match *self {
            Sha512WordA::Const(v) => std::array::from_fn(|k| LinearComb::constant(Fp::new(sp8_u32(((v >> (8 * k)) & 0xFF) as u32)))),
            Sha512WordA::Dyn { sp, .. } => std::array::from_fn(|k| LinearComb::var(sp[k])),
            Sha512WordA::DynPlain(_) => unreachable!(),
        }
    }
    fn const_val(&self) -> Option<u64> {
        if let Sha512WordA::Const(v) = *self { Some(v) } else { None }
    }
}

impl Sha512WordE {
    fn to_state_in(self) -> StateIn64 {
        match self {
            Sha512WordE::Const(v) => StateIn64::Const(v),
            Sha512WordE::Dyn { bytes, .. } | Sha512WordE::DynPlain(bytes) => StateIn64::Dyn(bytes),
        }
    }
    fn sp_lcs(&self) -> [LinearComb; 8] {
        match *self {
            Sha512WordE::Const(v) => std::array::from_fn(|k| LinearComb::constant(Fp::new(sp8_u32(((v >> (8 * k)) & 0xFF) as u32)))),
            Sha512WordE::Dyn { sp, .. } => std::array::from_fn(|k| LinearComb::var(sp[k])),
            Sha512WordE::DynPlain(_) => unreachable!(),
        }
    }
    fn const_val(&self) -> Option<u64> {
        if let Sha512WordE::Const(v) = *self { Some(v) } else { None }
    }
}

impl StateIn64 {
    fn to_lcs(self) -> [LinearComb; 8] {
        match self {
            StateIn64::Const(v) => const_u64_to_lcs(v),
            StateIn64::Dyn(b) => word64_to_lcs(&b),
        }
    }
    fn eval_u64(self, cs: &ConstraintSystem) -> u64 {
        match self {
            StateIn64::Const(v) => v,
            StateIn64::Dyn(b) => eval_word64(cs, &b),
        }
    }
}

impl Sha512WordW {
    fn as_lcs(&self) -> [LinearComb; 8] {
        match *self {
            Sha512WordW::Const(v) => const_u64_to_lcs(v),
            Sha512WordW::Plain(b)
            | Sha512WordW::S0Only { bytes: b, .. }
            | Sha512WordW::S1Only { bytes: b, .. }
            | Sha512WordW::Both { bytes: b, .. } => word64_to_lcs(&b),
        }
    }
    fn eval_u64(&self, cs: &ConstraintSystem) -> u64 {
        match *self {
            Sha512WordW::Const(v) => v,
            Sha512WordW::Plain(b)
            | Sha512WordW::S0Only { bytes: b, .. }
            | Sha512WordW::S1Only { bytes: b, .. }
            | Sha512WordW::Both { bytes: b, .. } => eval_word64(cs, &b),
        }
    }
    fn const_val(&self) -> Option<u64> {
        if let Sha512WordW::Const(v) = *self { Some(v) } else { None }
    }
}

fn prepare_sha512_a(cs: &mut ConstraintSystem, id_a: u32, inp: StateIn64) -> Sha512WordA {
    match inp {
        StateIn64::Const(v) => Sha512WordA::Const(v),
        StateIn64::Dyn(bytes) => {
            let mut sp = [0; 8];
            let mut hi4 = [0; 8];
            let mut h27 = [0; 8];
            for i in 0..8 {
                let b = cs.z[bytes[i]].0;
                sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
                hi4[i] = cs.alloc_witness(Fp::new(sp_hi(b, 4)));
                h27[i] = cs.alloc_witness(Fp::new(sp_hi(b, 2) + sp_hi(b, 7)));
                cs.add_lookup(
                    id_a,
                    vec![
                        LinearComb::var(bytes[i]),
                        LinearComb::var(sp[i]),
                        LinearComb::var(hi4[i]),
                        LinearComb::var(h27[i]),
                    ],
                );
            }
            Sha512WordA::Dyn { bytes, sp, hi4, h27 }
        }
    }
}

fn prepare_sha512_e(cs: &mut ConstraintSystem, id_e: u32, inp: StateIn64) -> Sha512WordE {
    match inp {
        StateIn64::Const(v) => Sha512WordE::Const(v),
        StateIn64::Dyn(bytes) => {
            let mut sp = [0; 8]; let mut hi1 = [0; 8]; let mut hi2 = [0; 8]; let mut hi6 = [0; 8];
            for i in 0..8 {
                let b = cs.z[bytes[i]].0;
                sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
                hi1[i] = cs.alloc_witness(Fp::new(sp_hi(b, 1)));
                hi2[i] = cs.alloc_witness(Fp::new(sp_hi(b, 2)));
                hi6[i] = cs.alloc_witness(Fp::new(sp_hi(b, 6)));
                cs.add_lookup(
                    id_e,
                    vec![
                        LinearComb::var(bytes[i]), LinearComb::var(sp[i]),
                        LinearComb::var(hi1[i]), LinearComb::var(hi2[i]), LinearComb::var(hi6[i]),
                    ],
                );
            }
            Sha512WordE::Dyn { bytes, sp, hi1, hi2, hi6 }
        }
    }
}

fn prepare_sha512_w_role(
    cs: &mut ConstraintSystem,
    tids: ShaTableIds,
    bytes: Word64Bytes,
    idx: usize,
    enforce_bytes_if_plain: bool,
) -> Sha512WordW {
    let need_s0 = (1..=64).contains(&idx);
    let need_s1 = (14..=77).contains(&idx);
    match (need_s0, need_s1) {
        (false, false) => {
            if enforce_bytes_if_plain {
                for &bv in &bytes { enforce_byte(cs, tids.id_byte, bv); }
            }
            Sha512WordW::Plain(bytes)
        }
        (true, false) => {
            let mut sp = [0; 8];
            let b0 = cs.z[bytes[0]].0;
            sp[0] = cs.alloc_witness(Fp::new(sp8_u32(b0)));
            let hi1_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 1)));
            let hi7_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 7)));
            cs.add_lookup(
                tids.id_sha512_w_s0,
                vec![
                    LinearComb::var(bytes[0]),
                    LinearComb::var(sp[0]),
                    LinearComb::var(hi1_0),
                    LinearComb::var(hi7_0),
                ],
            );
            let mut h17_hi = [0; 7];
            for i in 1..8 {
                let b = cs.z[bytes[i]].0;
                sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
                h17_hi[i - 1] = cs.alloc_witness(Fp::new(sp_hi(b, 1) + sp_hi(b, 7)));
                cs.add_lookup(
                    tids.id_sha512_w_s0_hi,
                    vec![
                        LinearComb::var(bytes[i]),
                        LinearComb::var(sp[i]),
                        LinearComb::var(h17_hi[i - 1]),
                    ],
                );
            }
            Sha512WordW::S0Only { bytes, sp, hi1_0, hi7_0, h17_hi }
        }
        (false, true) => {
            let mut sp = [0; 8]; let mut hi3 = [0; 8]; let mut hi5 = [0; 8]; let mut hi6 = [0; 8];
            for i in 0..8 {
                let b = cs.z[bytes[i]].0;
                sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
                hi3[i] = cs.alloc_witness(Fp::new(sp_hi(b, 3)));
                hi5[i] = cs.alloc_witness(Fp::new(sp_hi(b, 5)));
                hi6[i] = cs.alloc_witness(Fp::new(sp_hi(b, 6)));
                cs.add_lookup(
                    tids.id_sha512_w_s1,
                    vec![
                        LinearComb::var(bytes[i]), LinearComb::var(sp[i]),
                        LinearComb::var(hi3[i]), LinearComb::var(hi5[i]), LinearComb::var(hi6[i]),
                    ],
                );
            }
            Sha512WordW::S1Only { bytes, sp, hi3, hi5, hi6 }
        }
        (true, true) => {
            let mut sp = [0; 8];
            let mut hi3 = [0; 8];
            let mut hi5 = [0; 8];
            let mut hi6 = [0; 8];
            let b0 = cs.z[bytes[0]].0;
            sp[0] = cs.alloc_witness(Fp::new(sp8_u32(b0)));
            let hi1_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 1)));
            hi3[0] = cs.alloc_witness(Fp::new(sp_hi(b0, 3)));
            hi5[0] = cs.alloc_witness(Fp::new(sp_hi(b0, 5)));
            hi6[0] = cs.alloc_witness(Fp::new(sp_hi(b0, 6)));
            let hi7_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 7)));
            cs.add_lookup(
                tids.id_sha512_w_both,
                vec![
                    LinearComb::var(bytes[0]),
                    LinearComb::var(sp[0]),
                    LinearComb::var(hi1_0),
                    LinearComb::var(hi3[0]),
                    LinearComb::var(hi5[0]),
                    LinearComb::var(hi6[0]),
                    LinearComb::var(hi7_0),
                ],
            );
            let mut h17_hi = [0; 7];
            for i in 1..8 {
                let b = cs.z[bytes[i]].0;
                sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
                h17_hi[i - 1] = cs.alloc_witness(Fp::new(sp_hi(b, 1) + sp_hi(b, 7)));
                hi3[i] = cs.alloc_witness(Fp::new(sp_hi(b, 3)));
                hi5[i] = cs.alloc_witness(Fp::new(sp_hi(b, 5)));
                hi6[i] = cs.alloc_witness(Fp::new(sp_hi(b, 6)));
                cs.add_lookup(
                    tids.id_sha512_w_both_hi,
                    vec![
                        LinearComb::var(bytes[i]),
                        LinearComb::var(sp[i]),
                        LinearComb::var(h17_hi[i - 1]),
                        LinearComb::var(hi3[i]),
                        LinearComb::var(hi5[i]),
                        LinearComb::var(hi6[i]),
                    ],
                );
            }
            Sha512WordW::Both { bytes, sp, hi1_0, hi7_0, h17_hi, hi3, hi5, hi6 }
        }
    }
}

/// Complete FIPS 180-4 SHA-512 compression gadget with compile-time constant propagation
/// and zero-waste split unpack tables!
/// If `enforce_out_bytes` is false, caller guarantees output words are immediately fed into
/// another SHA-512 compression (whose `prepare` lookup enforces byte range!).
fn gadget_sha512_compress_inner(
    cs: &mut ConstraintSystem,
    tids: ShaTableIds,
    state_in: &[StateIn64; 8],
    block_be: &[ByteInput; 128],
    enforce_out_bytes: bool,
) -> [Word64Bytes; 8] {
    // 1. Parse 16 initial message words W[0..16] — keep all-constant words as `Sha512WordW::Const(u64)`!
    let mut w_words: Vec<Sha512WordW> = Vec::with_capacity(80);
    for i in 0..16usize {
        let mut all_const = true;
        let mut val = 0u64;
        for j in 0..8 {
            match block_be[8 * i + (7 - j)] {
                ByteInput::Const(b) => val |= (b as u64) << (8 * j),
                ByteInput::Dyn(_) => { all_const = false; break; }
            }
        }
        if all_const {
            w_words.push(Sha512WordW::Const(val));
        } else {
            let le_bytes: Word64Bytes = std::array::from_fn(|j| match block_be[8 * i + (7 - j)] {
                ByteInput::Dyn(v) => v,
                ByteInput::Const(b) => {
                    let v = cs.alloc_witness(Fp::new(b as u32));
                    cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(b as u32)));
                    v
                }
            });
            w_words.push(prepare_sha512_w_role(cs, tids, le_bytes, i, false));
        }
    }

    // 2. Message schedule W[16..80] with constant folding!
    for i in 16..80usize {
        let (s0_const, s0_lcs) = match w_words[i - 15] {
            Sha512WordW::Const(v) => {
                let s0 = v.rotate_right(1) ^ v.rotate_right(8) ^ (v >> 7);
                (Some(s0), const_u64_to_lcs(s0))
            }
            Sha512WordW::S0Only { sp, hi1_0, hi7_0, h17_hi, .. }
            | Sha512WordW::Both { sp, hi1_0, hi7_0, h17_hi, .. } => {
                // Fused σ0(w) = ROTR(1) + ROTR(8) + SHR(7) using `h17 = hi1 + hi7` on bytes 1..7!
                // Note: 4^(8-1) + 4^(8-7) = 16384 + 4 = 16388, and 4^8 = 65536.
                let s0_sum: [LinearComb; 8] = std::array::from_fn(|k| {
                    let mut lc = LinearComb::var(sp[(k + 1) % 8]); // ROTR(8)[k] = sp[(k+1)%8]
                    if k == 0 {
                        lc.add_term(hi1_0, Fp::ONE);
                        lc.add_term(hi7_0, Fp::ONE);
                        lc.add_term(sp[1], Fp::new(16388));
                        lc.add_term(h17_hi[0], -Fp::new(65536));
                    } else if k < 7 {
                        lc.add_term(h17_hi[k - 1], Fp::ONE);
                        lc.add_term(sp[k + 1], Fp::new(16388));
                        lc.add_term(h17_hi[k], -Fp::new(65536));
                    } else {
                        // k == 7: ROTR(1) wraps byte 0 (`16384*sp[0] - 65536*hi1_0`), SHR(7) drops byte 0
                        lc.add_term(h17_hi[6], Fp::ONE);
                        lc.add_term(sp[0], Fp::new(16384));
                        lc.add_term(hi1_0, -Fp::new(65536));
                    }
                    lc
                });
                (None, unpack_xor8_word(cs, tids.id_xor8, &s0_sum))
            }
            _ => unreachable!("W[i-15] must have s0 splits!"),
        };

        let (s1_const, s1_lcs) = match w_words[i - 2] {
            Sha512WordW::Const(v) => {
                let s1 = v.rotate_right(19) ^ v.rotate_right(61) ^ (v >> 6);
                (Some(s1), const_u64_to_lcs(s1))
            }
            Sha512WordW::S1Only { sp, hi3, hi5, hi6, .. } | Sha512WordW::Both { sp, hi3, hi5, hi6, .. } => {
                let r19 = rotr_sparse_lcs(&sp, &hi3, 19);
                let r61 = rotr_sparse_lcs(&sp, &hi5, 61);
                let sh6 = shr_sparse_lcs(&sp, &hi6, 6);
                let s1_sum: [LinearComb; 8] = std::array::from_fn(|k| {
                    let mut lc = r19[k].clone();
                    lc.add_lc(&r61[k], Fp::ONE);
                    lc.add_lc(&sh6[k], Fp::ONE);
                    lc
                });
                (None, unpack_xor8_word(cs, tids.id_xor8, &s1_sum))
            }
            _ => unreachable!("W[i-2] must have s1 splits!"),
        };

        // If all 4 addends are compile-time constants, keep W[i] constant (ZERO vars/lookups/constraints!)
        if let (Some(w16), Some(s0v), Some(w7), Some(s1v)) = (
            w_words[i - 16].const_val(),
            s0_const,
            w_words[i - 7].const_val(),
            s1_const,
        ) {
            w_words.push(Sha512WordW::Const(w16.wrapping_add(s0v).wrapping_add(w7).wrapping_add(s1v)));
            continue;
        }

        let w_val = w_words[i - 16]
            .eval_u64(cs)
            .wrapping_add(eval_lcs64(cs, &s0_lcs))
            .wrapping_add(w_words[i - 7].eval_u64(cs))
            .wrapping_add(eval_lcs64(cs, &s1_lcs));
        let out_b: Word64Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new(((w_val >> (8 * k)) & 0xFF) as u32)));
        let prepared = prepare_sha512_w_role(cs, tids, out_b, i, true);

        let mut const_acc = 0u64;
        let mut ops: Vec<[LinearComb; 8]> = Vec::with_capacity(4);
        if let Some(v) = w_words[i - 16].const_val() { const_acc = const_acc.wrapping_add(v); } else { ops.push(w_words[i - 16].as_lcs()); }
        if let Some(v) = s0_const { const_acc = const_acc.wrapping_add(v); } else { ops.push(s0_lcs); }
        if let Some(v) = w_words[i - 7].const_val() { const_acc = const_acc.wrapping_add(v); } else { ops.push(w_words[i - 7].as_lcs()); }
        if let Some(v) = s1_const { const_acc = const_acc.wrapping_add(v); } else { ops.push(s1_lcs); }
        let op_refs: Vec<&[LinearComb; 8]> = ops.iter().collect();
        enforce_add_mod64(cs, tids.id_u3, &op_refs, const_acc, &out_b);
        w_words.push(prepared);
    }

    // 3. Initial working variables a..h (zero witness vars if `state_in` is compile-time constant!)
    let mut a = prepare_sha512_a(cs, tids.id_sha512_a, state_in[0]);
    let mut b = prepare_sha512_a(cs, tids.id_sha512_a, state_in[1]);
    let mut c = prepare_sha512_a(cs, tids.id_sha512_a, state_in[2]);
    let mut d = state_in[3];
    let mut e = prepare_sha512_e(cs, tids.id_sha512_e, state_in[4]);
    let mut f = prepare_sha512_e(cs, tids.id_sha512_e, state_in[5]);
    let mut g = prepare_sha512_e(cs, tids.id_sha512_e, state_in[6]);
    let mut h = state_in[7];

    // 4. 80 Compression Rounds!
    for i in 0..80usize {
        // S1(e) = ROTR(14) ^ ROTR(18) ^ ROTR(41)
        let (s1_const, s1_lcs) = match e {
            Sha512WordE::Const(v) => {
                let s1 = v.rotate_right(14) ^ v.rotate_right(18) ^ v.rotate_right(41);
                (Some(s1), const_u64_to_lcs(s1))
            }
            Sha512WordE::Dyn { sp, hi1, hi2, hi6, .. } => {
                let e14 = rotr_sparse_lcs(&sp, &hi6, 14);
                let e18 = rotr_sparse_lcs(&sp, &hi2, 18);
                let e41 = rotr_sparse_lcs(&sp, &hi1, 41);
                let s1_sum: [LinearComb; 8] = std::array::from_fn(|k| {
                    let mut lc = e14[k].clone();
                    lc.add_lc(&e18[k], Fp::ONE);
                    lc.add_lc(&e41[k], Fp::ONE);
                    lc
                });
                (None, unpack_xor8_word(cs, tids.id_xor8, &s1_sum))
            }
            Sha512WordE::DynPlain(_) => unreachable!(),
        };

        // Ch(e, f, g) via `T_and8` (or pure constant if e, f, g are all const!)
        let (ch_const, ch_lcs) = match (e.const_val(), f.const_val(), g.const_val()) {
            (Some(ev), Some(fv), Some(gv)) => {
                let chv = (ev & fv) ^ ((!ev) & gv);
                (Some(chv), const_u64_to_lcs(chv))
            }
            _ => {
                let esp = e.sp_lcs();
                let fsp = f.sp_lcs();
                let gsp = g.sp_lcs();
                (None, gadget_ch_sparse_lcs(cs, tids.id_and8, &esp, &fsp, &gsp))
            }
        };

        // S0(a) = ROTR(28) ^ ROTR(34) ^ ROTR(39)
        let (s0_const, s0_lcs) = match a {
            Sha512WordA::Const(v) => {
                let s0 = v.rotate_right(28) ^ v.rotate_right(34) ^ v.rotate_right(39);
                (Some(s0), const_u64_to_lcs(s0))
            }
            Sha512WordA::Dyn { sp, hi4, h27, .. } => {
                // Fused Σ0(a) = ROTR(28) + (ROTR(34) + ROTR(39)) using `h27 = hi2 + hi7`!
                // Both ROTR(34) and ROTR(39) have byte-shift q = 4; 4^(8-2) + 4^(8-7) = 4096 + 4 = 4100.
                let a28 = rotr_sparse_lcs(&sp, &hi4, 28);
                let s0_sum: [LinearComb; 8] = std::array::from_fn(|k| {
                    let mut lc = a28[k].clone();
                    let j4 = (k + 4) % 8;
                    let j5 = (k + 5) % 8;
                    lc.add_term(h27[j4], Fp::ONE);
                    lc.add_term(sp[j5], Fp::new(4100));
                    lc.add_term(h27[j5], -Fp::new(65536));
                    lc
                });
                (None, unpack_xor8_word(cs, tids.id_xor8, &s0_sum))
            }
            Sha512WordA::DynPlain(_) => unreachable!(),
        };

        // Maj(a, b, c) via 256-row `T_maj4` (or pure constant if a, b, c are all const!)
        let (maj_const, maj_lcs) = match (a.const_val(), b.const_val(), c.const_val()) {
            (Some(av), Some(bv), Some(cv)) => {
                let mv = (av & bv) ^ (av & cv) ^ (bv & cv);
                (Some(mv), const_u64_to_lcs(mv))
            }
            _ => {
                let asp = a.sp_lcs();
                let bsp = b.sp_lcs();
                let csp = c.sp_lcs();
                let maj_sum: [LinearComb; 8] = std::array::from_fn(|k| {
                    let mut lc = asp[k].clone();
                    lc.add_lc(&bsp[k], Fp::ONE);
                    lc.add_lc(&csp[k], Fp::ONE);
                    lc
                });
                (None, unpack_maj4_word(cs, tids.id_maj4, &maj_sum))
            }
        };

        let t1_val = h
            .eval_u64(cs)
            .wrapping_add(eval_lcs64(cs, &s1_lcs))
            .wrapping_add(eval_lcs64(cs, &ch_lcs))
            .wrapping_add(SHA512_K[i])
            .wrapping_add(w_words[i].eval_u64(cs));
        let e_new_val = d.eval_u64(cs).wrapping_add(t1_val);
        let a_new_val = t1_val
            .wrapping_add(eval_lcs64(cs, &s0_lcs))
            .wrapping_add(eval_lcs64(cs, &maj_lcs));

        // Common t1 constant & dynamic operands
        let mut t1_const = SHA512_K[i];
        let mut t1_ops: Vec<[LinearComb; 8]> = Vec::with_capacity(4);
        if let StateIn64::Const(v) = h { t1_const = t1_const.wrapping_add(v); } else { t1_ops.push(h.to_lcs()); }
        if let Some(v) = s1_const { t1_const = t1_const.wrapping_add(v); } else { t1_ops.push(s1_lcs); }
        if let Some(v) = ch_const { t1_const = t1_const.wrapping_add(v); } else { t1_ops.push(ch_lcs); }
        if let Some(v) = w_words[i].const_val() { t1_const = t1_const.wrapping_add(v); } else { t1_ops.push(w_words[i].as_lcs()); }

        // e_new = d + t1
        let e_new = if t1_ops.is_empty() && matches!(d, StateIn64::Const(_)) {
            Sha512WordE::Const(e_new_val)
        } else {
            let e_new_b: Word64Bytes =
                std::array::from_fn(|k| cs.alloc_witness(Fp::new(((e_new_val >> (8 * k)) & 0xFF) as u32)));
            let mut e_const = t1_const;
            let mut e_ops = t1_ops.clone();
            if let StateIn64::Const(v) = d { e_const = e_const.wrapping_add(v); } else { e_ops.push(d.to_lcs()); }
            let e_refs: Vec<&[LinearComb; 8]> = e_ops.iter().collect();
            enforce_add_mod64(cs, tids.id_u3, &e_refs, e_const, &e_new_b);
            if i < 79 {
                prepare_sha512_e(cs, tids.id_sha512_e, StateIn64::Dyn(e_new_b))
            } else {
                for &bv in &e_new_b { enforce_byte(cs, tids.id_byte, bv); }
                Sha512WordE::DynPlain(e_new_b)
            }
        };

        // a_new = t1 + S0 + Maj
        let a_new = if t1_ops.is_empty() && s0_const.is_some() && maj_const.is_some() {
            Sha512WordA::Const(a_new_val)
        } else {
            let a_new_b: Word64Bytes =
                std::array::from_fn(|k| cs.alloc_witness(Fp::new(((a_new_val >> (8 * k)) & 0xFF) as u32)));
            let mut a_const = t1_const;
            let mut a_ops = t1_ops;
            if let Some(v) = s0_const { a_const = a_const.wrapping_add(v); } else { a_ops.push(s0_lcs); }
            if let Some(v) = maj_const { a_const = a_const.wrapping_add(v); } else { a_ops.push(maj_lcs); }
            let a_refs: Vec<&[LinearComb; 8]> = a_ops.iter().collect();
            enforce_add_mod64(cs, tids.id_u3, &a_refs, a_const, &a_new_b);
            if i < 79 {
                prepare_sha512_a(cs, tids.id_sha512_a, StateIn64::Dyn(a_new_b))
            } else {
                for &bv in &a_new_b { enforce_byte(cs, tids.id_byte, bv); }
                Sha512WordA::DynPlain(a_new_b)
            }
        };

        h = g.to_state_in();
        g = f;
        f = e;
        e = e_new;
        d = c.to_state_in();
        c = b;
        b = a;
        a = a_new;
    }

    // 5. Final state feed-forward: state_out[k] = (state_in[k] + working[k]) mod 2^64
    let final_work = [
        a.to_state_in(), b.to_state_in(), c.to_state_in(), d,
        e.to_state_in(), f.to_state_in(), g.to_state_in(), h,
    ];
    std::array::from_fn(|idx| {
        let sum_val = state_in[idx].eval_u64(cs).wrapping_add(final_work[idx].eval_u64(cs));
        let out_b: Word64Bytes = std::array::from_fn(|k| {
            let v = cs.alloc_witness(Fp::new(((sum_val >> (8 * k)) & 0xFF) as u32));
            if enforce_out_bytes || idx == 3 || idx == 7 {
                // Note: idx 3 (d) and idx 7 (h) aren't passed to `prepare_sha512_{a,e}` in next block, so always byte-check them!
                enforce_byte(cs, tids.id_byte, v);
            }
            v
        });
        let mut c_add = 0u64;
        let mut ops: Vec<[LinearComb; 8]> = Vec::with_capacity(2);
        if let StateIn64::Const(v) = state_in[idx] { c_add = c_add.wrapping_add(v); } else { ops.push(state_in[idx].to_lcs()); }
        if let StateIn64::Const(v) = final_work[idx] { c_add = c_add.wrapping_add(v); } else { ops.push(final_work[idx].to_lcs()); }
        let op_refs: Vec<&[LinearComb; 8]> = ops.iter().collect();
        enforce_add_mod64(cs, tids.id_u3, &op_refs, c_add, &out_b);
        out_b
    })
}

/// Convert 8 SHA-512 state words (`Word64Bytes`) into 64 big-endian digest bytes!
pub fn sha512_state_to_be_bytes(st: &[Word64Bytes; 8]) -> [Var; 64] {
    std::array::from_fn(|i| st[i / 8][7 - (i % 8)])
}

/// Gadget for `HMAC-SHA512` with precomputed constant `(inner_mid, outer_mid)` (for `"Bitcoin seed"`, 2 compressions!)
pub fn gadget_hmac_sha512_const_key(
    cs: &mut ConstraintSystem,
    tids: ShaTableIds,
    inner_mid: [u64; 8],
    outer_mid: [u64; 8],
    msg_bytes: &[Var],
) -> [Var; 64] {
    assert!(msg_bytes.len() <= 111);
    let inner_bits: u128 = (128 + msg_bytes.len() as u128) * 8;
    let inner_len_be = inner_bits.to_be_bytes();
    let mut inner_blk = [ByteInput::Const(0); 128];
    for (i, &mv) in msg_bytes.iter().enumerate() {
        inner_blk[i] = ByteInput::Dyn(mv);
    }
    inner_blk[msg_bytes.len()] = ByteInput::Const(0x80);
    for i in 0..16 {
        inner_blk[112 + i] = ByteInput::Const(inner_len_be[i]);
    }
    let in_st: [StateIn64; 8] = std::array::from_fn(|i| StateIn64::Const(inner_mid[i]));
    // Inner digest bytes enter W[0..8] of outer block (`W[0]` isn't prepared -> enforce_out_bytes=true for safety on W[0]!)
    let inner_out_st = gadget_sha512_compress_inner(cs, tids, &in_st, &inner_blk, true);
    let inner_digest = sha512_state_to_be_bytes(&inner_out_st);

    let outer_bits: u128 = (128 + 64) * 8;
    let outer_len_be = outer_bits.to_be_bytes();
    let mut outer_blk = [ByteInput::Const(0); 128];
    for i in 0..64 {
        outer_blk[i] = ByteInput::Dyn(inner_digest[i]);
    }
    outer_blk[64] = ByteInput::Const(0x80);
    for i in 0..16 {
        outer_blk[112 + i] = ByteInput::Const(outer_len_be[i]);
    }
    let out_st: [StateIn64; 8] = std::array::from_fn(|i| StateIn64::Const(outer_mid[i]));
    let final_st = gadget_sha512_compress_inner(cs, tids, &out_st, &outer_blk, true);
    sha512_state_to_be_bytes(&final_st)
}

/// Gadget for `HMAC-SHA512(key_32B, msg_37B)` (4 SHA-512 compressions, used for every BIP-32 child derivation!).
pub fn gadget_hmac_sha512_key32(
    cs: &mut ConstraintSystem,
    tids: ShaTableIds,
    key_32: &[Var; 32],
    msg_bytes: &[Var],
) -> [Var; 64] {
    assert!(msg_bytes.len() <= 111);
    let iv_const: [StateIn64; 8] = std::array::from_fn(|i| StateIn64::Const(SHA512_IV[i]));

    // Compute BOTH `ipad[0..32]` and `opad[0..32]` in ONE `T_hmac_xor` lookup per byte!
    // Bytes `32..128` are compile-time constants `0x36` / `0x5c` -> ZERO witness vars & ZERO lookups!
    let mut ipad = [ByteInput::Const(0x36); 128];
    let mut opad = [ByteInput::Const(0x5c); 128];
    for i in 0..32 {
        let kb = cs.z[key_32[i]].0;
        let ip_v = cs.alloc_witness(Fp::new(kb ^ 0x36));
        let op_v = cs.alloc_witness(Fp::new(kb ^ 0x5c));
        cs.add_lookup(
            tids.id_hmac_xor,
            vec![LinearComb::var(key_32[i]), LinearComb::var(ip_v), LinearComb::var(op_v)],
        );
        ipad[i] = ByteInput::Dyn(ip_v);
        opad[i] = ByteInput::Dyn(op_v);
    }

    // Inner hash: compress(IV, ipad) -> compress(mid, msg || pad)
    // Midstate `inner_mid` goes directly into `state_in` of next compress (idx 0,1,2,4,5,6 are checked by `prepare`!)
    let inner_mid = gadget_sha512_compress_inner(cs, tids, &iv_const, &ipad, false);
    let inner_mid_in: [StateIn64; 8] = std::array::from_fn(|i| StateIn64::Dyn(inner_mid[i]));
    let inner_bits: u128 = (128 + msg_bytes.len() as u128) * 8;
    let inner_len_be = inner_bits.to_be_bytes();
    let mut inner_blk = [ByteInput::Const(0); 128];
    for (i, &mv) in msg_bytes.iter().enumerate() {
        inner_blk[i] = ByteInput::Dyn(mv);
    }
    inner_blk[msg_bytes.len()] = ByteInput::Const(0x80);
    for i in 0..16 {
        inner_blk[112 + i] = ByteInput::Const(inner_len_be[i]);
    }
    let inner_st = gadget_sha512_compress_inner(cs, tids, &inner_mid_in, &inner_blk, true);
    let inner_digest = sha512_state_to_be_bytes(&inner_st);

    // Outer hash: compress(IV, opad) -> compress(mid, inner_digest || pad)
    let outer_mid = gadget_sha512_compress_inner(cs, tids, &iv_const, &opad, false);
    let outer_mid_in: [StateIn64; 8] = std::array::from_fn(|i| StateIn64::Dyn(outer_mid[i]));
    let outer_bits: u128 = (128 + 64) * 8;
    let outer_len_be = outer_bits.to_be_bytes();
    let mut outer_blk = [ByteInput::Const(0); 128];
    for i in 0..64 {
        outer_blk[i] = ByteInput::Dyn(inner_digest[i]);
    }
    outer_blk[64] = ByteInput::Const(0x80);
    for i in 0..16 {
        outer_blk[112 + i] = ByteInput::Const(outer_len_be[i]);
    }
    let final_st = gadget_sha512_compress_inner(cs, tids, &outer_mid_in, &outer_blk, true);
    sha512_state_to_be_bytes(&final_st)
}

// ============================================================================
// SHA-256 Compression Gadget (FIPS 180-4, 64 rounds, Split Unpack Sparse-Base4!)
// ============================================================================

pub const SHA256_IV: [u32; 8] = [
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

#[derive(Clone, Copy)]
struct Sha256Word {
    bytes: Word32Bytes,
    sp: [Var; 4],
    hi1: [Var; 4],
    hi2: [Var; 4],
    hi3: [Var; 4],
    hi5: [Var; 4],
    hi6: [Var; 4],
    hi7: [Var; 4],
}

fn prepare_sha256_word(cs: &mut ConstraintSystem, id_256: u32, bytes: Word32Bytes) -> Sha256Word {
    let mut sp = [0; 4];
    let mut hi1 = [0; 4]; let mut hi2 = [0; 4]; let mut hi3 = [0; 4];
    let mut hi5 = [0; 4]; let mut hi6 = [0; 4]; let mut hi7 = [0; 4];
    for i in 0..4 {
        let b = cs.z[bytes[i]].0;
        sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
        hi1[i] = cs.alloc_witness(Fp::new(sp_hi(b, 1)));
        hi2[i] = cs.alloc_witness(Fp::new(sp_hi(b, 2)));
        hi3[i] = cs.alloc_witness(Fp::new(sp_hi(b, 3)));
        hi5[i] = cs.alloc_witness(Fp::new(sp_hi(b, 5)));
        hi6[i] = cs.alloc_witness(Fp::new(sp_hi(b, 6)));
        hi7[i] = cs.alloc_witness(Fp::new(sp_hi(b, 7)));
        cs.add_lookup(
            id_256,
            vec![
                LinearComb::var(bytes[i]), LinearComb::var(sp[i]),
                LinearComb::var(hi1[i]), LinearComb::var(hi2[i]), LinearComb::var(hi3[i]),
                LinearComb::var(hi5[i]), LinearComb::var(hi6[i]), LinearComb::var(hi7[i]),
            ],
        );
    }
    Sha256Word { bytes, sp, hi1, hi2, hi3, hi5, hi6, hi7 }
}

fn eval_lcs32(cs: &ConstraintSystem, lcs: &[LinearComb; 4]) -> u32 {
    let mut out = 0u32;
    for i in 0..4 {
        out |= (lcs[i].eval(&cs.z).0) << (8 * i);
    }
    out
}

/// Complete FIPS 180-4 SHA-256 compression gadget (64 rounds, 64-byte big-endian block).
pub fn gadget_sha256_compress(
    cs: &mut ConstraintSystem,
    tids: ShaTableIds,
    state_in: &[Word32Bytes; 8],
    block_be: &[Var; 64],
) -> [Word32Bytes; 8] {
    let mut w_words: Vec<Sha256Word> = Vec::with_capacity(64);
    for i in 0..16usize {
        let le_bytes: Word32Bytes = std::array::from_fn(|j| block_be[4 * i + (3 - j)]);
        if i == 0 {
            w_words.push(Sha256Word {
                bytes: le_bytes, sp: [0; 4], hi1: [0; 4], hi2: [0; 4], hi3: [0; 4],
                hi5: [0; 4], hi6: [0; 4], hi7: [0; 4],
            });
        } else {
            w_words.push(prepare_sha256_word(cs, tids.id_sha256_all, le_bytes));
        }
    }

    for i in 16..64usize {
        let wm15 = w_words[i - 15];
        let r7 = rotr_sparse_lcs(&wm15.sp, &wm15.hi7, 7);
        let r18 = rotr_sparse_lcs(&wm15.sp, &wm15.hi2, 18);
        let sh3 = shr_sparse_lcs(&wm15.sp, &wm15.hi3, 3);
        let s0_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = r7[k].clone();
            lc.add_lc(&r18[k], Fp::ONE);
            lc.add_lc(&sh3[k], Fp::ONE);
            lc
        });
        let s0_lc = unpack_xor8_word(cs, tids.id_xor8, &s0_sum);

        let wm2 = w_words[i - 2];
        let r17 = rotr_sparse_lcs(&wm2.sp, &wm2.hi1, 17);
        let r19 = rotr_sparse_lcs(&wm2.sp, &wm2.hi3, 19);
        let sh10 = shr_sparse_lcs(&wm2.sp, &wm2.hi2, 10);
        let s1_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = r17[k].clone();
            lc.add_lc(&r19[k], Fp::ONE);
            lc.add_lc(&sh10[k], Fp::ONE);
            lc
        });
        let s1_lc = unpack_xor8_word(cs, tids.id_xor8, &s1_sum);

        let w_val = eval_word32(cs, &w_words[i - 16].bytes)
            .wrapping_add(eval_lcs32(cs, &s0_lc))
            .wrapping_add(eval_word32(cs, &w_words[i - 7].bytes))
            .wrapping_add(eval_lcs32(cs, &s1_lc));
        let out_b: Word32Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new((w_val >> (8 * k)) & 0xFF)));
        let prep = if i < 62 {
            prepare_sha256_word(cs, tids.id_sha256_all, out_b)
        } else {
            for &bv in &out_b { enforce_byte(cs, tids.id_byte, bv); }
            Sha256Word {
                bytes: out_b, sp: [0; 4], hi1: [0; 4], hi2: [0; 4], hi3: [0; 4],
                hi5: [0; 4], hi6: [0; 4], hi7: [0; 4],
            }
        };
        let op1 = word32_to_lcs(&w_words[i - 16].bytes);
        let op3 = word32_to_lcs(&w_words[i - 7].bytes);
        enforce_add_mod32(cs, tids.id_byte, &[&op1, &s0_lc, &op3, &s1_lc], 0, &out_b);
        w_words.push(prep);
    }

    let mut a = prepare_sha256_word(cs, tids.id_sha256_all, state_in[0]);
    let mut b = prepare_sha256_word(cs, tids.id_sha256_all, state_in[1]);
    let mut c = prepare_sha256_word(cs, tids.id_sha256_all, state_in[2]);
    let mut d = state_in[3];
    let mut e = prepare_sha256_word(cs, tids.id_sha256_all, state_in[4]);
    let mut f = prepare_sha256_word(cs, tids.id_sha256_all, state_in[5]);
    let mut g = prepare_sha256_word(cs, tids.id_sha256_all, state_in[6]);
    let mut h = state_in[7];

    for i in 0..64usize {
        let e6 = rotr_sparse_lcs(&e.sp, &e.hi6, 6);
        let e11 = rotr_sparse_lcs(&e.sp, &e.hi3, 11);
        let e25 = rotr_sparse_lcs(&e.sp, &e.hi1, 25);
        let s1_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = e6[k].clone();
            lc.add_lc(&e11[k], Fp::ONE);
            lc.add_lc(&e25[k], Fp::ONE);
            lc
        });
        let s1_lc = unpack_xor8_word(cs, tids.id_xor8, &s1_sum);
        let esp: [LinearComb; 4] = std::array::from_fn(|k| LinearComb::var(e.sp[k]));
        let fsp: [LinearComb; 4] = std::array::from_fn(|k| LinearComb::var(f.sp[k]));
        let gsp: [LinearComb; 4] = std::array::from_fn(|k| LinearComb::var(g.sp[k]));
        let ch_lcs = gadget_ch_sparse_lcs(cs, tids.id_and8, &esp, &fsp, &gsp);

        let a2 = rotr_sparse_lcs(&a.sp, &a.hi2, 2);
        let a13 = rotr_sparse_lcs(&a.sp, &a.hi5, 13);
        let a22 = rotr_sparse_lcs(&a.sp, &a.hi6, 22);
        let s0_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = a2[k].clone();
            lc.add_lc(&a13[k], Fp::ONE);
            lc.add_lc(&a22[k], Fp::ONE);
            lc
        });
        let s0_lc = unpack_xor8_word(cs, tids.id_xor8, &s0_sum);

        let maj_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = LinearComb::var(a.sp[k]);
            lc.add_term(b.sp[k], Fp::ONE);
            lc.add_term(c.sp[k], Fp::ONE);
            lc
        });
        let maj_lc = unpack_maj4_word(cs, tids.id_maj4, &maj_sum);

        let t1_val = eval_word32(cs, &h)
            .wrapping_add(eval_lcs32(cs, &s1_lc))
            .wrapping_add(eval_lcs32(cs, &ch_lcs))
            .wrapping_add(SHA256_K[i])
            .wrapping_add(eval_word32(cs, &w_words[i].bytes));
        let e_new_val = eval_word32(cs, &d).wrapping_add(t1_val);
        let a_new_val = t1_val
            .wrapping_add(eval_lcs32(cs, &s0_lc))
            .wrapping_add(eval_lcs32(cs, &maj_lc));

        let e_new_b: Word32Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new((e_new_val >> (8 * k)) & 0xFF)));
        let a_new_b: Word32Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new((a_new_val >> (8 * k)) & 0xFF)));

        let e_new = if i < 63 {
            prepare_sha256_word(cs, tids.id_sha256_all, e_new_b)
        } else {
            for &bv in &e_new_b { enforce_byte(cs, tids.id_byte, bv); }
            Sha256Word {
                bytes: e_new_b, sp: [0; 4], hi1: [0; 4], hi2: [0; 4], hi3: [0; 4],
                hi5: [0; 4], hi6: [0; 4], hi7: [0; 4],
            }
        };
        let a_new = if i < 63 {
            prepare_sha256_word(cs, tids.id_sha256_all, a_new_b)
        } else {
            for &bv in &a_new_b { enforce_byte(cs, tids.id_byte, bv); }
            Sha256Word {
                bytes: a_new_b, sp: [0; 4], hi1: [0; 4], hi2: [0; 4], hi3: [0; 4],
                hi5: [0; 4], hi6: [0; 4], hi7: [0; 4],
            }
        };

        let d_lc = word32_to_lcs(&d);
        let h_lc = word32_to_lcs(&h);
        let w_lc = word32_to_lcs(&w_words[i].bytes);

        enforce_add_mod32(cs, tids.id_byte, &[&d_lc, &h_lc, &s1_lc, &ch_lcs, &w_lc], SHA256_K[i], &e_new_b);
        enforce_add_mod32(cs, tids.id_byte, &[&h_lc, &s1_lc, &ch_lcs, &w_lc, &s0_lc, &maj_lc], SHA256_K[i], &a_new_b);

        h = g.bytes;
        g = f;
        f = e;
        e = e_new;
        d = c.bytes;
        c = b;
        b = a;
        a = a_new;
    }

    let final_work = [a.bytes, b.bytes, c.bytes, d, e.bytes, f.bytes, g.bytes, h];
    std::array::from_fn(|idx| {
        let sum_val = eval_word32(cs, &state_in[idx]).wrapping_add(eval_word32(cs, &final_work[idx]));
        let out_b: Word32Bytes = std::array::from_fn(|k| {
            let v = cs.alloc_witness(Fp::new((sum_val >> (8 * k)) & 0xFF));
            enforce_byte(cs, tids.id_byte, v);
            v
        });
        let op1 = word32_to_lcs(&state_in[idx]);
        let op2 = word32_to_lcs(&final_work[idx]);
        enforce_add_mod32(cs, tids.id_byte, &[&op1, &op2], 0, &out_b);
        out_b
    })
}

pub fn sha256_state_to_be_bytes(st: &[Word32Bytes; 8]) -> [Var; 32] {
    std::array::from_fn(|i| st[i / 4][3 - (i % 4)])
}

/// Single-block SHA-256 gadget with custom IV (`prefix_bytes` already hashed, `msg.len() <= 55`).
pub fn gadget_sha256_single_block(
    cs: &mut ConstraintSystem,
    tids: ShaTableIds,
    iv: [u32; 8],
    prefix_bytes: u64,
    msg: &[Var],
) -> [Var; 32] {
    assert!(msg.len() <= 55);
    let zero_v = cs.alloc_witness(Fp::ZERO);
    cs.enforce_eq(LinearComb::var(zero_v), LinearComb::zero());
    let pad80 = cs.alloc_witness(Fp::new(0x80));
    cs.enforce_eq(LinearComb::var(pad80), LinearComb::constant(Fp::new(0x80)));

    let total_bits = (prefix_bytes + msg.len() as u64) * 8;
    let len_be = total_bits.to_be_bytes();
    let mut blk = [zero_v; 64];
    for (i, &mv) in msg.iter().enumerate() {
        blk[i] = mv;
    }
    blk[msg.len()] = pad80;
    for i in 0..8 {
        let bv = cs.alloc_witness(Fp::new(len_be[i] as u32));
        cs.enforce_eq(LinearComb::var(bv), LinearComb::constant(Fp::new(len_be[i] as u32)));
        blk[56 + i] = bv;
    }
    let st_in: [Word32Bytes; 8] = std::array::from_fn(|i| alloc_const_word32(cs, iv[i]));
    let st_out = gadget_sha256_compress(cs, tids, &st_in, &blk);
    sha256_state_to_be_bytes(&st_out)
}
