//! Sparse R1CS + LogUp Lookup Constraint System over KoalaBear `F_p`.
//!
//! Layout of full vector `z`:
//!   `z[0] = 1` (constant ONE wire)
//!   `z[1 .. 1 + num_pub]` = public inputs (e.g., 72-byte `roasbeef` journal bytes!)
//!   `z[1 + num_pub ..]`  = private witness `w` (committed via WHIR!)
//!
//! Each R1CS constraint `i`: `(A_i · z) * (B_i · z) = (C_i · z)`.
//! Each LogUp lookup `j`: `(table_id, col_0, col_1, ...)` (up to `MAX_TUPLE_COLS` linear combinations of `z`)
//! MUST exist in the fixed public lookup table `tables[table_id]`.

use crate::koala::Fp;
use crate::sha_bitgkr::ShaBitGkrSchedule;
use std::collections::HashMap;

pub type Var = usize;

/// Sparse linear combination `sum_k coeff_k * z[var_k]`.
#[derive(Clone, Debug, Default)]
pub struct LinearComb {
    pub terms: Vec<(Var, Fp)>,
}

impl LinearComb {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    pub fn constant(c: Fp) -> Self {
        if c == Fp::ZERO {
            Self::zero()
        } else {
            Self { terms: vec![(0, c)] }
        }
    }

    pub fn var(v: Var) -> Self {
        Self { terms: vec![(v, Fp::ONE)] }
    }

    pub fn scaled_var(v: Var, c: Fp) -> Self {
        if c == Fp::ZERO {
            Self::zero()
        } else {
            Self { terms: vec![(v, c)] }
        }
    }

    pub fn add_term(&mut self, v: Var, c: Fp) {
        if c != Fp::ZERO {
            self.terms.push((v, c));
        }
    }

    pub fn add_lc(&mut self, other: &LinearComb, scale: Fp) {
        if scale == Fp::ZERO {
            return;
        }
        for &(v, c) in &other.terms {
            self.add_term(v, c * scale);
        }
    }

    #[inline]
    pub fn eval(&self, z: &[Fp]) -> Fp {
        let mut acc = Fp::ZERO;
        for &(v, c) in &self.terms {
            acc += z[v] * c;
        }
        acc
    }
}

/// One public lookup table (e.g., `T_sp8`, `T_unpack4`, `T_G8`).
/// Every row is a fixed tuple `[table_id, v_0, v_1, ...]` of `Fp` values.
#[derive(Clone, Debug)]
pub struct LookupTable {
    pub id: u32,
    pub name: &'static str,
    pub rows: Vec<Vec<Fp>>,
    /// Fast map from row tuple -> local row index inside `self.rows` (for prover multiplicity counting).
    row_index: HashMap<Vec<u32>, usize>,
}

impl LookupTable {
    pub fn new(id: u32, name: &'static str, rows: Vec<Vec<Fp>>) -> Self {
        let mut row_index = HashMap::with_capacity(rows.len() * 2);
        for (i, r) in rows.iter().enumerate() {
            let key: Vec<u32> = r.iter().map(|x| x.0).collect();
            row_index.insert(key, i);
        }
        Self { id, name, rows, row_index }
    }

    pub fn find_row(&self, vals: &[Fp]) -> Option<usize> {
        let key: Vec<u32> = vals.iter().map(|x| x.0).collect();
        self.row_index.get(&key).copied()
    }
}

/// One lookup query asserting that `(table_id, eval(cols[0]), eval(cols[1]), ...)` lies in `tables[table_id]`.
#[derive(Clone, Debug)]
pub struct LookupQuery {
    pub table_id: u32,
    pub cols: Vec<LinearComb>,
}

/// Complete sparse R1CS + LogUp Constraint System (shared public circuit structure + witness assignment).
pub struct ConstraintSystem {
    pub num_pub: usize,
    /// Full assignment `z`: `z[0] = 1`, `z[1..1+num_pub]` = public inputs, rest = private witness.
    pub z: Vec<Fp>,
    pub constraints: Vec<(LinearComb, LinearComb, LinearComb)>,
    pub tables: Vec<LookupTable>,
    pub lookups: Vec<LookupQuery>,
    /// Optional 3-bit packed SHA-512 / SHA-256 Virtual Bit-GKR schedule (empty for legacy/tiny circuits).
    pub sha_bitgkr: ShaBitGkrSchedule,
}

impl ConstraintSystem {
    pub fn new() -> Self {
        Self {
            num_pub: 0,
            z: vec![Fp::ONE], // z[0] == 1 always
            constraints: Vec::new(),
            tables: Vec::new(),
            lookups: Vec::new(),
            sha_bitgkr: ShaBitGkrSchedule::default(),
        }
    }

    /// Allocate a public input variable (MUST be called before allocating private witness variables!).
    pub fn alloc_public(&mut self, val: Fp) -> Var {
        assert_eq!(self.z.len(), 1 + self.num_pub, "allocate all public inputs before private witness!");
        let v = self.z.len();
        self.z.push(val);
        self.num_pub += 1;
        v
    }

    /// Allocate a private witness variable.
    #[inline]
    pub fn alloc_witness(&mut self, val: Fp) -> Var {
        let v = self.z.len();
        self.z.push(val);
        v
    }

    /// Add one R1CS constraint: `a * b = c`.
    #[inline]
    pub fn enforce(&mut self, a: LinearComb, b: LinearComb, c: LinearComb) {
        self.constraints.push((a, b, c));
    }

    /// Enforce linear equality `a = b` via `(a - b) * 1 = 0`.
    #[inline]
    pub fn enforce_eq(&mut self, mut a: LinearComb, b: LinearComb) {
        a.add_lc(&b, -Fp::ONE);
        self.enforce(a, LinearComb::constant(Fp::ONE), LinearComb::zero());
    }

    /// Enforce Boolean bit `v * (v - 1) = 0`.
    #[inline]
    pub fn enforce_bool(&mut self, v: Var) {
        let mut vm1 = LinearComb::var(v);
        vm1.add_term(0, -Fp::ONE);
        self.enforce(LinearComb::var(v), vm1, LinearComb::zero());
    }

    /// Register a fixed public lookup table.
    pub fn add_table(&mut self, table: LookupTable) {
        assert_eq!(table.id as usize, self.tables.len(), "table ids must be sequential 0,1,...");
        self.tables.push(table);
    }

    /// Add a LogUp lookup query asserting `(table_id, cols...) ∈ tables[table_id]`.
    #[inline]
    pub fn add_lookup(&mut self, table_id: u32, cols: Vec<LinearComb>) {
        self.lookups.push(LookupQuery { table_id, cols });
    }

    /// Total number of table rows across all registered tables.
    pub fn total_table_rows(&self) -> usize {
        self.tables.iter().map(|t| t.rows.len()).sum()
    }

    /// Compute exact prover multiplicities `mults` (one per flattened table row) and verify
    /// that EVERY R1CS constraint and EVERY LogUp lookup is satisfied!
    pub fn check_and_build_multiplicities(&self) -> Result<Vec<Fp>, String> {
        // 1. Check all R1CS constraints
        for (i, (a, b, c)) in self.constraints.iter().enumerate() {
            let av = a.eval(&self.z);
            let bv = b.eval(&self.z);
            let cv = c.eval(&self.z);
            if av * bv != cv {
                return Err(format!(
                    "R1CS constraint {} failed: {} * {} != {}",
                    i, av.0, bv.0, cv.0
                ));
            }
        }

        // 2. Check all LogUp lookups and count multiplicities
        let mut table_offsets = Vec::with_capacity(self.tables.len());
        let mut total_rows = 0usize;
        for t in &self.tables {
            table_offsets.push(total_rows);
            total_rows += t.rows.len();
        }
        let mut mults = vec![0u32; total_rows];

        for (j, q) in self.lookups.iter().enumerate() {
            let tab = &self.tables[q.table_id as usize];
            let vals: Vec<Fp> = q.cols.iter().map(|lc| lc.eval(&self.z)).collect();
            match tab.find_row(&vals) {
                Some(local_idx) => {
                    mults[table_offsets[q.table_id as usize] + local_idx] += 1;
                }
                None => {
                    return Err(format!(
                        "LogUp lookup {} failed in table '{}': tuple {:?} not found",
                        j,
                        tab.name,
                        vals.iter().map(|x| x.0).collect::<Vec<_>>()
                    ));
                }
            }
        }

        // 3. Check 3-bit SHA Bit-GKR witness invariants if active
        if self.sha_bitgkr.is_active() {
            self.sha_bitgkr.check_witness(self)?;
        }

        Ok(mults.into_iter().map(Fp::new).collect())
    }

    /// Build our standard 256-entry `T_sp8` table (`byte -> (byte, sp4_lo, sp4_hi)`)
    /// and 256-entry `T_unpack4` table (`s -> (s, xor4, maj4)`), Lean-verified in `SparseBase4.lean`!
    pub fn register_sha_sparse4_tables(&mut self) -> (u32, u32) {
        let sp4 = |x: u32| -> u32 {
            (x & 1) + 4 * ((x >> 1) & 1) + 16 * ((x >> 2) & 1) + 64 * ((x >> 3) & 1)
        };
        let mut sp8_rows = Vec::with_capacity(256);
        for b in 0u32..256 {
            sp8_rows.push(vec![Fp::new(b), Fp::new(sp4(b & 0xF)), Fp::new(sp4(b >> 4))]);
        }
        let id_sp8 = self.tables.len() as u32;
        self.add_table(LookupTable::new(id_sp8, "T_sp8", sp8_rows));

        let mut unpack4_rows = Vec::with_capacity(256);
        for s in 0u32..256 {
            let xor4 = (s & 1)
                + 2 * ((s >> 2) & 1)
                + 4 * ((s >> 4) & 1)
                + 8 * ((s >> 6) & 1);
            let maj4 = ((s >> 1) & 1)
                + 2 * ((s >> 3) & 1)
                + 4 * ((s >> 5) & 1)
                + 8 * ((s >> 7) & 1);
            unpack4_rows.push(vec![Fp::new(s), Fp::new(xor4), Fp::new(maj4)]);
        }
        let id_unpack4 = self.tables.len() as u32;
        self.add_table(LookupTable::new(id_unpack4, "T_unpack4", unpack4_rows));
        (id_sp8, id_unpack4)
    }
}
