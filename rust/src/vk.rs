//! Zero-Copy Palette-Compressed Flat-CSR Verifier Key (`vk.bin`, magic `BPQVK004`).
//!
//! Features:
//! - Discards `ConstraintSystem::z` witness values and `LookupTable::row_index` hash maps.
//! - Canonicalizes (merges duplicate variables, drops zero terms) R1CS & LogUp linear combinations.
//! - Compresses all `Fp` coefficients through a `u16` constant palette (`~14K` unique constants),
//!   cutting `vk.bin` by ~25% and storing the entire binary in ONE 4-byte-aligned `Vec<u32>`
//!   with ZERO second copy on load (`from_file` reads straight into `Vec<u32>`!).
//! - Verifies canonical FIPS 180-4 SHA-256 integrity using hardware ARMv8 `FEAT_SHA256` / x86 SHA-NI!

use crate::koala::{Fp, KOALA_P};
use crate::r1cs::{ConstraintSystem, LinearComb};
use crate::sha_bitgkr::{
    BitWordRef, RhsAddEq, RhsWordOp, ShaBitGkrSchedule, ShaBitRow, BITGKR_BLIND_ROWS,
    BITGKR_D_BLIND_LEN, BITGKR_NUM_STREAMS,
};
use crate::sha_hw::sha256_compress_fast;
use std::collections::HashMap;
use std::fs::File;
use std::io::Read;
use std::path::Path;

pub const VK_MAGIC: [u8; 8] = *b"BPQVK004";
pub const VK_VERSION: u32 = 4;

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// Hardware-accelerated standard FIPS 180-4 SHA-256 over arbitrary byte slices (`~2.5 GB/s` on M5 Pro!).
pub fn sha256_hw_bytes(data: &[u8]) -> [u8; 32] {
    let mut st = SHA256_IV;
    let mut chunks = data.chunks_exact(64);
    for ch in &mut chunks {
        let blk: &[u8; 64] = ch.try_into().unwrap();
        sha256_compress_fast(&mut st, blk);
    }
    let rem = chunks.remainder();
    let mut last = [0u8; 64];
    last[..rem.len()].copy_from_slice(rem);
    last[rem.len()] = 0x80;
    let total_bits = (data.len() as u64).wrapping_mul(8);
    if rem.len() >= 56 {
        sha256_compress_fast(&mut st, &last);
        last = [0u8; 64];
    }
    last[56..64].copy_from_slice(&total_bits.to_be_bytes());
    sha256_compress_fast(&mut st, &last);

    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
    }
    out
}

#[inline]
fn round_up_u16_words(count: usize) -> usize {
    (count + 1) / 2
}

/// Canonicalize a `LinearComb`: merge duplicate variables mod `KOALA_P` and drop zero terms.
fn canonicalize_lc(lc: &LinearComb, out: &mut Vec<(u32, u32)>) {
    out.clear();
    if lc.terms.is_empty() {
        return;
    }
    if lc.terms.len() == 1 {
        let (v, c) = lc.terms[0];
        if c.0 != 0 {
            out.push((v as u32, c.0));
        }
        return;
    }
    for &(v, c) in &lc.terms {
        if c.0 != 0 {
            out.push((v as u32, c.0));
        }
    }
    out.sort_unstable_by_key(|&(v, _)| v);
    let mut w = 0usize;
    let mut i = 0usize;
    while i < out.len() {
        let var = out[i].0;
        let mut acc = Fp(out[i].1);
        i += 1;
        while i < out.len() && out[i].0 == var {
            acc += Fp(out[i].1);
            i += 1;
        }
        if acc.0 != 0 {
            out[w] = (var, acc.0);
            w += 1;
        }
    }
    out.truncate(w);
}

#[derive(Clone, Debug)]
pub struct VerifierKey {
    pub seed_len: u32,
    pub claim_version: u32,
    pub lane_id: u32,
    pub purpose: u32,
    pub batch_n: u32,
    pub num_pub: usize,
    pub num_priv: usize,
    pub num_constraints: usize,
    pub num_lookups: usize,
    pub num_tables: usize,
    pub total_table_rows: usize,
    pub palette_len: usize,
    pub r1cs_nnz: usize,
    pub total_cols: usize,
    pub lookup_nnz: usize,
    pub total_t_vals: usize,
    /// Single 4-byte-aligned backing store for the entire `vk.bin` file (zero second copy!).
    raw_words: Vec<u32>,
    /// Word offsets (in `u32` units) into `raw_words` for every CSR section.
    off_palette: usize,
    off_r1cs_lc_ptr: usize,
    off_r1cs_var: usize,
    off_r1cs_cidx: usize,
    off_lookup_tid: usize,
    off_lookup_col_ptr: usize,
    off_col_term_ptr: usize,
    off_lookup_var: usize,
    off_lookup_cidx: usize,
    off_table_id: usize,
    off_table_arity: usize,
    off_table_row_count: usize,
    off_table_vals: usize,
    pub table_val_offset: Vec<usize>,
    pub sha_bitgkr: ShaBitGkrSchedule,
    pub vk_hash: [u8; 32],
}

impl VerifierKey {
    #[inline]
    fn u32_slice(&self, word_off: usize, len: usize) -> &[u32] {
        &self.raw_words[word_off..word_off + len]
    }

    #[inline]
    fn u16_slice(&self, word_off: usize, len: usize) -> &[u16] {
        #[cfg(target_endian = "little")]
        unsafe {
            let ptr = self.raw_words.as_ptr().add(word_off) as *const u16;
            std::slice::from_raw_parts(ptr, len)
        }
        #[cfg(not(target_endian = "little"))]
        {
            compile_error!("big-endian zero-copy u16 view not supported")
        }
    }

    #[inline]
    pub fn palette(&self) -> &[u32] {
        self.u32_slice(self.off_palette, self.palette_len)
    }
    #[inline]
    pub fn r1cs_lc_ptr(&self) -> &[u32] {
        self.u32_slice(self.off_r1cs_lc_ptr, 3 * self.num_constraints + 1)
    }
    #[inline]
    pub fn r1cs_var(&self) -> &[u32] {
        self.u32_slice(self.off_r1cs_var, self.r1cs_nnz)
    }
    #[inline]
    pub fn r1cs_cidx(&self) -> &[u16] {
        self.u16_slice(self.off_r1cs_cidx, self.r1cs_nnz)
    }
    #[inline]
    pub fn lookup_table_id(&self) -> &[u16] {
        self.u16_slice(self.off_lookup_tid, self.num_lookups)
    }
    #[inline]
    pub fn lookup_col_ptr(&self) -> &[u32] {
        self.u32_slice(self.off_lookup_col_ptr, self.num_lookups + 1)
    }
    #[inline]
    pub fn col_term_ptr(&self) -> &[u32] {
        self.u32_slice(self.off_col_term_ptr, self.total_cols + 1)
    }
    #[inline]
    pub fn lookup_var(&self) -> &[u32] {
        self.u32_slice(self.off_lookup_var, self.lookup_nnz)
    }
    #[inline]
    pub fn lookup_cidx(&self) -> &[u16] {
        self.u16_slice(self.off_lookup_cidx, self.lookup_nnz)
    }
    #[inline]
    pub fn table_id(&self) -> &[u32] {
        self.u32_slice(self.off_table_id, self.num_tables)
    }
    #[inline]
    pub fn table_arity(&self) -> &[u16] {
        self.u16_slice(self.off_table_arity, self.num_tables)
    }
    #[inline]
    pub fn table_row_count(&self) -> &[u32] {
        self.u32_slice(self.off_table_row_count, self.num_tables)
    }
    #[inline]
    pub fn table_vals(&self) -> &[u32] {
        self.u32_slice(self.off_table_vals, self.total_t_vals)
    }

    #[inline]
    pub fn fp_at(val: u32) -> Fp {
        Fp(val)
    }

    /// Deterministically build a canonical Palette-CSR `VerifierKey` for default BIP-86 (`lane_id=0, purpose=86, batch_n=1`).
    pub fn from_cs(cs: &ConstraintSystem, seed_len: usize, claim_version: u32) -> Self {
        Self::from_cs_with_lane(cs, seed_len, claim_version, 0, 86, 1)
    }

    /// Deterministically build a canonical Palette-CSR `VerifierKey` binding `(seed_len, claim_version, lane_id, purpose, batch_n)`.
    pub fn from_cs_with_lane(
        cs: &ConstraintSystem,
        seed_len: usize,
        claim_version: u32,
        lane_id: u32,
        purpose: u32,
        batch_n: u32,
    ) -> Self {
        let num_pub = cs.num_pub;
        let num_priv = cs.z.len().saturating_sub(1 + num_pub);
        let num_constraints = cs.constraints.len();
        let num_lookups = cs.lookups.len();
        let num_tables = cs.tables.len();
        let total_table_rows = cs.total_table_rows();

        let mut palette: Vec<u32> = Vec::with_capacity(16384);
        let mut pal_map: HashMap<u32, u16> = HashMap::with_capacity(32768);
        let mut intern = |val: u32| -> u16 {
            if let Some(&idx) = pal_map.get(&val) {
                idx
            } else {
                assert!(palette.len() < u16::MAX as usize, "vk palette exceeded 65535 constants");
                let idx = palette.len() as u16;
                palette.push(val);
                pal_map.insert(val, idx);
                idx
            }
        };

        let mut tmp: Vec<(u32, u32)> = Vec::with_capacity(64);

        // 1. Canonicalized R1CS CSR
        let mut r1cs_lc_ptr = Vec::with_capacity(3 * num_constraints + 1);
        let mut r1cs_var = Vec::with_capacity(num_constraints * 12);
        let mut r1cs_cidx = Vec::with_capacity(num_constraints * 12);
        r1cs_lc_ptr.push(0u32);
        for (a, b, c) in &cs.constraints {
            for lc in [a, b, c] {
                canonicalize_lc(lc, &mut tmp);
                for &(v, coeff) in &tmp {
                    r1cs_var.push(v);
                    r1cs_cidx.push(intern(coeff));
                }
                r1cs_lc_ptr.push(r1cs_var.len() as u32);
            }
        }

        // 2. Canonicalized LogUp lookup CSR
        let mut lookup_tid = Vec::with_capacity(num_lookups);
        let mut lookup_col_ptr = Vec::with_capacity(num_lookups + 1);
        let total_cols: usize = cs.lookups.iter().map(|q| q.cols.len()).sum();
        let mut col_term_ptr = Vec::with_capacity(total_cols + 1);
        let mut lookup_var = Vec::with_capacity(total_cols * 2);
        let mut lookup_cidx = Vec::with_capacity(total_cols * 2);
        lookup_col_ptr.push(0u32);
        col_term_ptr.push(0u32);
        for q in &cs.lookups {
            assert!(q.table_id <= u16::MAX as u32);
            lookup_tid.push(q.table_id as u16);
            for col in &q.cols {
                canonicalize_lc(col, &mut tmp);
                for &(v, coeff) in &tmp {
                    lookup_var.push(v);
                    lookup_cidx.push(intern(coeff));
                }
                col_term_ptr.push(lookup_var.len() as u32);
            }
            lookup_col_ptr.push((col_term_ptr.len() - 1) as u32);
        }

        // 3. Flat lookup tables
        let mut table_id = Vec::with_capacity(num_tables);
        let mut table_arity = Vec::with_capacity(num_tables);
        let mut table_row_count = Vec::with_capacity(num_tables);
        let mut table_vals = Vec::with_capacity(total_table_rows * 4);
        for tab in &cs.tables {
            let arity = tab.rows.first().map(|r| r.len()).unwrap_or(0);
            table_id.push(tab.id);
            table_arity.push(arity as u16);
            table_row_count.push(tab.rows.len() as u32);
            for row in &tab.rows {
                for &elem in row {
                    table_vals.push(elem.0);
                }
            }
        }

        // 4. Compact Bit-GKR schedule words (empty if `cs.sha_bitgkr` is inactive)
        let mut bitgkr_words: Vec<u32> = Vec::new();
        if cs.sha_bitgkr.is_active() {
            let sb = &cs.sha_bitgkr;
            bitgkr_words.push(sb.words512_priv_start.len() as u32);
            bitgkr_words.push(sb.words256_priv_start.len() as u32);
            bitgkr_words.push(sb.carry_priv_slots.len() as u32);
            bitgkr_words.push(sb.rows.len() as u32);
            bitgkr_words.push(sb.blind_rows.len() as u32);
            bitgkr_words.extend_from_slice(&sb.words512_priv_start);
            bitgkr_words.extend_from_slice(&sb.words256_priv_start);
            bitgkr_words.extend_from_slice(&sb.carry_priv_slots);
            for &(u_priv, outs, blk_start) in &sb.blind_rows {
                bitgkr_words.extend_from_slice(&u_priv);
                bitgkr_words.extend_from_slice(&outs);
                bitgkr_words.push(blk_start);
            }
            let push_wref = |dst: &mut Vec<u32>, wr: BitWordRef| match wr {
                BitWordRef::Zero => dst.push(0),
                BitWordRef::Const(v) => {
                    dst.push(1);
                    dst.push(v as u32);
                    dst.push((v >> 32) as u32);
                }
                BitWordRef::Dyn512(idx) => {
                    dst.push(2);
                    dst.push(idx);
                }
                BitWordRef::Dyn256(idx) => {
                    dst.push(3);
                    dst.push(idx);
                }
            };
            let push_eq = |dst: &mut Vec<u32>, eq: &RhsAddEq| {
                if !eq.active {
                    dst.push(0);
                    return;
                }
                dst.push(1);
                dst.extend_from_slice(&eq.const_sub);
                dst.extend_from_slice(&eq.carry_priv_slots);
                dst.push(eq.ops.len() as u32);
                for op in &eq.ops {
                    match *op {
                        RhsWordOp::Limbs3_64 { priv_slot, sign } => {
                            dst.push(0);
                            dst.push(priv_slot);
                            dst.push(if sign >= 0 { 1 } else { 0 });
                        }
                        RhsWordOp::Bytes64 { priv_slots, sign } => {
                            dst.push(1);
                            dst.extend_from_slice(&priv_slots);
                            dst.push(if sign >= 0 { 1 } else { 0 });
                        }
                        RhsWordOp::Limbs3_32 { priv_slot, sign } => {
                            dst.push(2);
                            dst.push(priv_slot);
                            dst.push(if sign >= 0 { 1 } else { 0 });
                        }
                        RhsWordOp::Bytes32 { priv_slots, sign } => {
                            dst.push(3);
                            dst.extend_from_slice(&priv_slots);
                            dst.push(if sign >= 0 { 1 } else { 0 });
                        }
                    }
                }
            };
            for row in &sb.rows {
                bitgkr_words.push(row.is_256 as u32);
                for wr in [row.e, row.f, row.g, row.a, row.b, row.c, row.w15, row.w2] {
                    push_wref(&mut bitgkr_words, wr);
                }
                push_eq(&mut bitgkr_words, &row.eq_e);
                push_eq(&mut bitgkr_words, &row.eq_a);
                push_eq(&mut bitgkr_words, &row.eq_w);
            }
        }

        // Assemble directly into ONE 4-byte-aligned `Vec<u32>`!
        let header_words = 20usize;
        let body_words = header_words
            + palette.len()
            + r1cs_lc_ptr.len()
            + r1cs_var.len()
            + round_up_u16_words(r1cs_cidx.len())
            + round_up_u16_words(lookup_tid.len())
            + lookup_col_ptr.len()
            + col_term_ptr.len()
            + lookup_var.len()
            + round_up_u16_words(lookup_cidx.len())
            + table_id.len()
            + round_up_u16_words(table_arity.len())
            + table_row_count.len()
            + table_vals.len()
            + bitgkr_words.len();
        let mut raw_words = Vec::with_capacity(body_words + 8);

        // Header: 20 u32 words (80 bytes)
        raw_words.push(u32::from_le_bytes(VK_MAGIC[0..4].try_into().unwrap()));
        raw_words.push(u32::from_le_bytes(VK_MAGIC[4..8].try_into().unwrap()));
        raw_words.push(VK_VERSION);
        raw_words.push(seed_len as u32);
        raw_words.push(claim_version);
        raw_words.push(num_pub as u32);
        raw_words.push(num_priv as u32);
        raw_words.push(num_constraints as u32);
        raw_words.push(num_lookups as u32);
        raw_words.push(num_tables as u32);
        raw_words.push(total_table_rows as u32);
        raw_words.push(palette.len() as u32);
        raw_words.push(r1cs_var.len() as u32);
        raw_words.push(total_cols as u32);
        raw_words.push(lookup_var.len() as u32);
        raw_words.push(table_vals.len() as u32);
        raw_words.push(bitgkr_words.len() as u32);
        raw_words.push(lane_id);
        raw_words.push(purpose);
        raw_words.push(batch_n);

        let push_u16s_padded = |dst: &mut Vec<u32>, src: &[u16]| {
            let mut it = src.chunks_exact(2);
            for pair in &mut it {
                dst.push((pair[0] as u32) | ((pair[1] as u32) << 16));
            }
            if let Some(&last) = it.remainder().first() {
                dst.push(last as u32);
            }
        };

        raw_words.extend_from_slice(&palette);
        raw_words.extend_from_slice(&r1cs_lc_ptr);
        raw_words.extend_from_slice(&r1cs_var);
        push_u16s_padded(&mut raw_words, &r1cs_cidx);
        push_u16s_padded(&mut raw_words, &lookup_tid);
        raw_words.extend_from_slice(&lookup_col_ptr);
        raw_words.extend_from_slice(&col_term_ptr);
        raw_words.extend_from_slice(&lookup_var);
        push_u16s_padded(&mut raw_words, &lookup_cidx);
        raw_words.extend_from_slice(&table_id);
        push_u16s_padded(&mut raw_words, &table_arity);
        raw_words.extend_from_slice(&table_row_count);
        raw_words.extend_from_slice(&table_vals);
        raw_words.extend_from_slice(&bitgkr_words);
        debug_assert_eq!(raw_words.len(), body_words);

        let body_bytes: &[u8] = unsafe {
            std::slice::from_raw_parts(raw_words.as_ptr() as *const u8, body_words * 4)
        };
        let hash = sha256_hw_bytes(body_bytes);
        for ch in hash.chunks_exact(4) {
            raw_words.push(u32::from_le_bytes(ch.try_into().unwrap()));
        }

        Self::from_raw_words(raw_words).expect("internal error: freshly built vk failed validation")
    }

    /// Zero-copy view of canonical `vk.bin` bytes (`body || sha256(body)`).
    pub fn as_bytes(&self) -> &[u8] {
        #[cfg(target_endian = "little")]
        unsafe {
            std::slice::from_raw_parts(self.raw_words.as_ptr() as *const u8, self.raw_words.len() * 4)
        }
        #[cfg(not(target_endian = "little"))]
        {
            compile_error!("big-endian zero-copy byte view not supported")
        }
    }

    /// Owned canonical `vk.bin` byte vector.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.as_bytes().to_vec()
    }

    /// Zero-copy load directly from disk into ONE 4-byte-aligned `Vec<u32>` (eliminates double allocation!).
    pub fn from_file(path: impl AsRef<Path>) -> Result<Self, String> {
        let mut f = File::open(path.as_ref()).map_err(|e| format!("vk.bin open error: {}", e))?;
        let meta_len = f
            .metadata()
            .map_err(|e| format!("vk.bin metadata error: {}", e))?
            .len() as usize;
        if !(80 + 32..=512 * 1024 * 1024).contains(&meta_len) || (meta_len % 4) != 0 {
            return Err("vk.bin: invalid file size (must be 112 B..=512 MB and 4-byte aligned)".into());
        }
        let mut raw_words = vec![0u32; meta_len / 4];
        let buf: &mut [u8] = unsafe {
            std::slice::from_raw_parts_mut(raw_words.as_mut_ptr() as *mut u8, meta_len)
        };
        f.read_exact(buf)
            .map_err(|e| format!("vk.bin read error: {}", e))?;
        Self::from_raw_words(raw_words)
    }

    /// Strict, bounds-checked, hardware-SHA-256-verified deserializer from bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 80 + 32 || (bytes.len() % 4) != 0 {
            return Err("vk.bin: invalid byte length".into());
        }
        let mut raw_words = vec![0u32; bytes.len() / 4];
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), raw_words.as_mut_ptr() as *mut u8, bytes.len());
        }
        Self::from_raw_words(raw_words)
    }

    fn from_raw_words(raw_words: Vec<u32>) -> Result<Self, String> {
        if raw_words.len() < 20 + 8 {
            return Err("vk.bin: truncated header/footer".into());
        }
        let body_words = raw_words.len() - 8;
        let full_bytes: &[u8] = unsafe {
            std::slice::from_raw_parts(raw_words.as_ptr() as *const u8, raw_words.len() * 4)
        };
        let body_bytes = &full_bytes[..body_words * 4];
        let expected_hash: [u8; 32] = full_bytes[body_words * 4..].try_into().unwrap();
        let actual_hash = sha256_hw_bytes(body_bytes);
        if actual_hash != expected_hash {
            return Err("vk.bin: SHA-256 integrity hash mismatch (corrupt verifier key)".into());
        }
        if body_bytes[0..8] != VK_MAGIC {
            return Err("vk.bin: bad magic header (expected BPQVK004)".into());
        }
        let version = raw_words[2];
        if version != VK_VERSION {
            return Err(format!("vk.bin: unsupported version {} (expected {})", version, VK_VERSION));
        }
        let seed_len = raw_words[3];
        let claim_version = raw_words[4];
        let num_pub = raw_words[5] as usize;
        let num_priv = raw_words[6] as usize;
        let num_constraints = raw_words[7] as usize;
        let num_lookups = raw_words[8] as usize;
        let num_tables = raw_words[9] as usize;
        let total_table_rows = raw_words[10] as usize;
        let palette_len = raw_words[11] as usize;
        let r1cs_nnz = raw_words[12] as usize;
        let total_cols = raw_words[13] as usize;
        let lookup_nnz = raw_words[14] as usize;
        let total_t_vals = raw_words[15] as usize;
        let bitgkr_word_len = raw_words[16] as usize;
        let lane_id = raw_words[17];
        let purpose = raw_words[18];
        let batch_n = raw_words[19];

        if palette_len > u16::MAX as usize {
            return Err("vk.bin: palette_len exceeds u16::MAX".into());
        }

        let mut pos = 20usize;
        let adv = |p: &mut usize, w: usize| -> Result<usize, String> {
            let start = *p;
            let end = start.checked_add(w).ok_or("vk.bin: section offset overflow")?;
            if end > body_words {
                return Err("vk.bin: section extends past body".into());
            }
            *p = end;
            Ok(start)
        };

        let off_palette = adv(&mut pos, palette_len)?;
        let off_r1cs_lc_ptr = adv(&mut pos, 3 * num_constraints + 1)?;
        let off_r1cs_var = adv(&mut pos, r1cs_nnz)?;
        let off_r1cs_cidx = adv(&mut pos, round_up_u16_words(r1cs_nnz))?;
        let off_lookup_tid = adv(&mut pos, round_up_u16_words(num_lookups))?;
        let off_lookup_col_ptr = adv(&mut pos, num_lookups + 1)?;
        let off_col_term_ptr = adv(&mut pos, total_cols + 1)?;
        let off_lookup_var = adv(&mut pos, lookup_nnz)?;
        let off_lookup_cidx = adv(&mut pos, round_up_u16_words(lookup_nnz))?;
        let off_table_id = adv(&mut pos, num_tables)?;
        let off_table_arity = adv(&mut pos, round_up_u16_words(num_tables))?;
        let off_table_row_count = adv(&mut pos, num_tables)?;
        let off_table_vals = adv(&mut pos, total_t_vals)?;
        let off_bitgkr = adv(&mut pos, bitgkr_word_len)?;

        if pos != body_words {
            return Err("vk.bin: trailing words after CSR+BitGKR sections".into());
        }

        let sha_bitgkr = if bitgkr_word_len == 0 {
            ShaBitGkrSchedule::default()
        } else {
            let bg = &raw_words[off_bitgkr..off_bitgkr + bitgkr_word_len];
            let mut bp = 0usize;
            let take1 = |p: &mut usize| -> Result<u32, String> {
                if *p >= bg.len() {
                    return Err("vk.bin: truncated bitgkr section".into());
                }
                let v = bg[*p];
                *p += 1;
                Ok(v)
            };
            let take_n = |p: &mut usize, n: usize| -> Result<&[u32], String> {
                let end = p.checked_add(n).ok_or("vk.bin: bitgkr offset overflow")?;
                if end > bg.len() {
                    return Err("vk.bin: truncated bitgkr array".into());
                }
                let sl = &bg[*p..end];
                *p = end;
                Ok(sl)
            };
            let n_w512 = take1(&mut bp)? as usize;
            let n_w256 = take1(&mut bp)? as usize;
            let n_carries = take1(&mut bp)? as usize;
            let n_rows = take1(&mut bp)? as usize;
            let n_blind = take1(&mut bp)? as usize;
            if n_rows + BITGKR_BLIND_ROWS > (1usize << 20) {
                return Err("vk.bin: bitgkr row count exceeds capacity".into());
            }
            let words512_priv_start = take_n(&mut bp, n_w512)?.to_vec();
            let words256_priv_start = take_n(&mut bp, n_w256)?.to_vec();
            let carry_priv_slots = take_n(&mut bp, n_carries)?.to_vec();
            if words512_priv_start.iter().any(|&s| (s as usize) + 22 > num_priv)
                || words256_priv_start.iter().any(|&s| (s as usize) + 11 > num_priv)
                || carry_priv_slots.iter().any(|&s| (s as usize) >= num_priv)
            {
                return Err("vk.bin: bitgkr priv_slot out of bounds".into());
            }
            let mut blind_rows = Vec::with_capacity(n_blind);
            for _ in 0..n_blind {
                let u_sl = take_n(&mut bp, BITGKR_NUM_STREAMS)?;
                let mut u_arr = [0u32; BITGKR_NUM_STREAMS];
                u_arr.copy_from_slice(u_sl);
                let o_sl = take_n(&mut bp, 3)?;
                let outs = [o_sl[0], o_sl[1], o_sl[2]];
                let blk_s = take1(&mut bp)?;
                if u_arr.iter().any(|&s| (s as usize) >= num_priv)
                    || outs.iter().any(|&s| (s as usize) >= num_priv)
                {
                    return Err("vk.bin: bitgkr blind_row slot out of bounds".into());
                }
                blind_rows.push((u_arr, outs, blk_s));
            }
            let parse_wref = |p: &mut usize| -> Result<BitWordRef, String> {
                match take1(p)? {
                    0 => Ok(BitWordRef::Zero),
                    1 => {
                        let lo = take1(p)? as u64;
                        let hi = take1(p)? as u64;
                        Ok(BitWordRef::Const(lo | (hi << 32)))
                    }
                    2 => {
                        let idx = take1(p)?;
                        if (idx as usize) >= n_w512 {
                            return Err("vk.bin: bitgkr Dyn512 index out of bounds".into());
                        }
                        Ok(BitWordRef::Dyn512(idx))
                    }
                    3 => {
                        let idx = take1(p)?;
                        if (idx as usize) >= n_w256 {
                            return Err("vk.bin: bitgkr Dyn256 index out of bounds".into());
                        }
                        Ok(BitWordRef::Dyn256(idx))
                    }
                    _ => Err("vk.bin: invalid bitgkr BitWordRef tag".into()),
                }
            };
            let parse_eq = |p: &mut usize, is_256: bool| -> Result<RhsAddEq, String> {
                let act = take1(p)?;
                if act == 0 {
                    return Ok(RhsAddEq::default());
                }
                if act != 1 {
                    return Err("vk.bin: invalid bitgkr eq active flag".into());
                }
                let cs_sl = take_n(p, 3)?;
                let const_sub = [cs_sl[0], cs_sl[1], cs_sl[2]];
                let ca_sl = take_n(p, 3)?;
                let carry_priv_slots = [ca_sl[0], ca_sl[1], ca_sl[2]];
                let n_l = if is_256 { 2 } else { 3 };
                for l in 0..n_l {
                    if (carry_priv_slots[l] as usize) >= num_priv {
                        return Err("vk.bin: bitgkr eq carry slot out of bounds".into());
                    }
                }
                let n_ops = take1(p)? as usize;
                let mut ops = Vec::with_capacity(n_ops);
                for _ in 0..n_ops {
                    let tag = take1(p)?;
                    match tag {
                        0 => {
                            let ps = take1(p)?;
                            let sf = take1(p)?;
                            if (ps as usize) + 22 > num_priv || sf > 1 {
                                return Err("vk.bin: bitgkr Limbs3_64 out of bounds".into());
                            }
                            ops.push(RhsWordOp::Limbs3_64 { priv_slot: ps, sign: if sf == 1 { 1 } else { -1 } });
                        }
                        1 => {
                            let psl = take_n(p, 8)?;
                            let sf = take1(p)?;
                            let mut arr = [0u32; 8];
                            arr.copy_from_slice(psl);
                            if arr.iter().any(|&s| (s as usize) >= num_priv) || sf > 1 {
                                return Err("vk.bin: bitgkr Bytes64 out of bounds".into());
                            }
                            ops.push(RhsWordOp::Bytes64 { priv_slots: arr, sign: if sf == 1 { 1 } else { -1 } });
                        }
                        2 => {
                            let ps = take1(p)?;
                            let sf = take1(p)?;
                            if (ps as usize) + 11 > num_priv || sf > 1 {
                                return Err("vk.bin: bitgkr Limbs3_32 out of bounds".into());
                            }
                            ops.push(RhsWordOp::Limbs3_32 { priv_slot: ps, sign: if sf == 1 { 1 } else { -1 } });
                        }
                        3 => {
                            let psl = take_n(p, 4)?;
                            let sf = take1(p)?;
                            let arr = [psl[0], psl[1], psl[2], psl[3]];
                            if arr.iter().any(|&s| (s as usize) >= num_priv) || sf > 1 {
                                return Err("vk.bin: bitgkr Bytes32 out of bounds".into());
                            }
                            ops.push(RhsWordOp::Bytes32 { priv_slots: arr, sign: if sf == 1 { 1 } else { -1 } });
                        }
                        _ => return Err("vk.bin: invalid bitgkr RhsWordOp tag".into()),
                    }
                }
                Ok(RhsAddEq { const_sub, ops, carry_priv_slots, active: true })
            };
            let mut rows = Vec::with_capacity(n_rows);
            for _ in 0..n_rows {
                let f256 = take1(&mut bp)?;
                if f256 > 1 {
                    return Err("vk.bin: invalid bitgkr is_256 flag".into());
                }
                let is_256 = f256 == 1;
                let e = parse_wref(&mut bp)?;
                let f = parse_wref(&mut bp)?;
                let g = parse_wref(&mut bp)?;
                let a = parse_wref(&mut bp)?;
                let b = parse_wref(&mut bp)?;
                let c = parse_wref(&mut bp)?;
                let w15 = parse_wref(&mut bp)?;
                let w2 = parse_wref(&mut bp)?;
                let eq_e = parse_eq(&mut bp, is_256)?;
                let eq_a = parse_eq(&mut bp, is_256)?;
                let eq_w = parse_eq(&mut bp, is_256)?;
                rows.push(ShaBitRow { is_256, e, f, g, a, b, c, w15, w2, eq_e, eq_a, eq_w });
            }
            if bp != bg.len() {
                return Err("vk.bin: trailing words in bitgkr section".into());
            }
            let sched = ShaBitGkrSchedule {
                words512_priv_start,
                words256_priv_start,
                carry_priv_slots,
                rows,
                blind_rows,
            };
            if sched.num_real_d() + BITGKR_D_BLIND_LEN > (1usize << 24) {
                return Err("vk.bin: bitgkr real_d exceeds Sumcheck B capacity".into());
            }
            sched
        };

        let mut vk = Self {
            seed_len,
            claim_version,
            lane_id,
            purpose,
            batch_n,
            num_pub,
            num_priv,
            num_constraints,
            num_lookups,
            num_tables,
            total_table_rows,
            palette_len,
            r1cs_nnz,
            total_cols,
            lookup_nnz,
            total_t_vals,
            raw_words,
            off_palette,
            off_r1cs_lc_ptr,
            off_r1cs_var,
            off_r1cs_cidx,
            off_lookup_tid,
            off_lookup_col_ptr,
            off_col_term_ptr,
            off_lookup_var,
            off_lookup_cidx,
            off_table_id,
            off_table_arity,
            off_table_row_count,
            off_table_vals,
            table_val_offset: Vec::with_capacity(num_tables),
            sha_bitgkr,
            vk_hash: actual_hash,
        };

        // Strict structural, palette-bounds, and canonical KoalaBear field-range checks
        let check_ptrs = |ptrs: &[u32], end_val: usize, label: &str| -> Result<(), String> {
            if ptrs.first().copied() != Some(0) || ptrs.last().copied() != Some(end_val as u32) {
                return Err(format!("vk.bin: invalid {} CSR boundary", label));
            }
            for w in ptrs.windows(2) {
                if w[0] > w[1] {
                    return Err(format!("vk.bin: non-monotonic {} CSR pointer", label));
                }
            }
            Ok(())
        };
        check_ptrs(vk.r1cs_lc_ptr(), r1cs_nnz, "r1cs_lc_ptr")?;
        check_ptrs(vk.lookup_col_ptr(), total_cols, "lookup_col_ptr")?;
        check_ptrs(vk.col_term_ptr(), lookup_nnz, "col_term_ptr")?;

        let max_var = (1 + num_pub + num_priv) as u32;
        if vk.r1cs_var().iter().any(|&v| v >= max_var)
            || vk.lookup_var().iter().any(|&v| v >= max_var)
        {
            return Err("vk.bin: variable index out of bounds".into());
        }
        let pal_u16 = palette_len as u16;
        if vk.r1cs_cidx().iter().any(|&c| c >= pal_u16)
            || vk.lookup_cidx().iter().any(|&c| c >= pal_u16)
        {
            return Err("vk.bin: palette coefficient index out of bounds".into());
        }
        if vk.palette().iter().any(|&c| c >= KOALA_P)
            || vk.table_vals().iter().any(|&c| c >= KOALA_P)
        {
            return Err("vk.bin: non-canonical KoalaBear field element >= p".into());
        }

        let mut row_sum = 0usize;
        let mut val_sum = 0usize;
        let arities = vk.table_arity().to_vec();
        let rcounts = vk.table_row_count().to_vec();
        for ti in 0..num_tables {
            vk.table_val_offset.push(val_sum);
            let rc = rcounts[ti] as usize;
            let ar = arities[ti] as usize;
            row_sum += rc;
            val_sum = val_sum
                .checked_add(rc.checked_mul(ar).ok_or("vk.bin: table size overflow")?)
                .ok_or("vk.bin: table value offset overflow")?;
        }
        if row_sum != total_table_rows || val_sum != total_t_vals {
            return Err("vk.bin: table row/value totals mismatch header".into());
        }

        Ok(vk)
    }
}
