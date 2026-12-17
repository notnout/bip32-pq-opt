//! 18-Core Parallel Prover & Fast Verifier for 3-Bit SHA-512 / SHA-256 Virtual Bit-GKR!
//!
//! Executes the 2-layer Bit-GKR reduction linking ALL SHA-512 & SHA-256 bitwise/addition constraints
//! directly to linear evaluations on `poly_w` (fused into WHIR Round 0 via SC3-Fusion):
//!   - **Sumcheck A (`11` `r`-vars Gruen `eq`-factored deg-3 + `6` `k`-vars deg-4):** `77` `G`-elements total.
//!   - **Sumcheck B (`17` `d`-vars deg-9):** unpacks 3-bit limbs via `(b1, b2)` + enforces `range8(x) = 0`
//!     and top-limb bit bounds (`x < 2` for SHA-512 bit 63, `x < 4` for SHA-256 bits 30..31): `156` `G`-elements total.
//!   - **Full Statistical HVZK:** CFS17 separable masks `mask_sca` (`deg 3/4`) & `mask_scb` (`deg 9`),
//!     7 R1CS-verified `Fp` blinding rows (`Fp^7 -> G` surjective on all 18 streams), and 128 fresh random
//!     3-bit limbs in `D[130,944..131,072]` (`384` bits >> `186`b `Fp6`).

use crate::koala::{ExtField, Fp};
use crate::sha_bitgkr::{
    eval_b1_ext, eval_b1_fp, eval_b2_ext, eval_b2_fp, eval_r8_ext, eval_r8_fp, gate_ch_ext,
    gate_ch_fp, gate_maj_ext, gate_maj_fp, gate_xor3_ext, gate_xor3_fp, BitWordRef, RhsAddEq,
    RhsWordOp, ShaBitGkrSchedule, BITGKR_D_BLIND_LEN, BITGKR_LOG_K, BITGKR_N_BITS,
    BITGKR_NUM_STREAMS,
};
use crate::spartan_whir::{
    build_eq_suffix_tables_pub, build_eq_table_pub, eval_deg_n_pub, fold_ext_vec_pub,
    fold_fp_to_ext_vec_pub, ZkPolyLayout,
};
use crate::transcript::Transcript;
use crate::whir_pcs::apply_lift_basis;
use std::thread;

#[inline]
fn num_threads() -> usize {
    thread::available_parallelism().map(|n| n.get()).unwrap_or(8).min(18)
}

/// Separable CFS17 mask for Sumcheck A (`deg 3` on first `log_r` `r`-vars, `deg 4` on last 6 `k`-vars).
pub struct ScaCfsMask<E: ExtField> {
    pub a0: E,
    pub r_coeffs: Vec<[E; 3]>,
    pub k_coeffs: [[E; 4]; BITGKR_LOG_K],
}

impl<E: ExtField> Drop for ScaCfsMask<E> {
    fn drop(&mut self) {
        crate::rng::zeroize_ext(std::slice::from_mut(&mut self.a0));
        for row in &mut self.r_coeffs {
            crate::rng::zeroize_ext(row);
        }
        for row in &mut self.k_coeffs {
            crate::rng::zeroize_ext(row);
        }
    }
}

impl<E: ExtField> ScaCfsMask<E> {
    pub fn sample(log_r: usize, rng: &mut crate::rng::ZkRng) -> Self {
        let a0 = rng.next_ext::<E>();
        let r_coeffs = (0..log_r)
            .map(|_| std::array::from_fn(|_| rng.next_ext::<E>()))
            .collect();
        let k_coeffs = std::array::from_fn(|_| std::array::from_fn(|_| rng.next_ext::<E>()));
        Self { a0, r_coeffs, k_coeffs }
    }

    pub fn write_to_poly(&self, poly_w: &mut [Fp], layout: &ZkPolyLayout, start_slot: usize) {
        let mut slot = start_slot;
        let mut put = |v: E| {
            for &c in v.coeffs() {
                poly_w[layout.slot_to_poly_idx(slot)] = c;
                slot += 1;
            }
        };
        put(self.a0);
        for row in &self.r_coeffs {
            for &v in row {
                put(v);
            }
        }
        for row in &self.k_coeffs {
            for &v in row {
                put(v);
            }
        }
    }

    /// Exact weighted sum `S = sum_{r in {0,1}^{log_r}, k in {0,1}^6} eq(tau_r, r) * R_A(r, k)`.
    pub fn partial_eq_sum(&self, tau_r: &[E]) -> E {
        let f64 = Fp::new(64);
        let f32 = Fp::new(32);
        let mut r_part = self.a0;
        for i in 0..self.r_coeffs.len() {
            let cs = self.r_coeffs[i][0] + self.r_coeffs[i][1] + self.r_coeffs[i][2];
            r_part += tau_r[i] * cs;
        }
        let mut k_part = E::ZERO;
        for j in 0..BITGKR_LOG_K {
            k_part += self.k_coeffs[j][0]
                + self.k_coeffs[j][1]
                + self.k_coeffs[j][2]
                + self.k_coeffs[j][3];
        }
        r_part.scale_fp(f64) + k_part.scale_fp(f32)
    }

    /// Evaluate `h_R(t)` for `t ∈ {0, 2, 3}` during Gruen `eq`-factored `r`-round `round_i ∈ 0..log_r`.
    pub fn r_round_evals_023(&self, round_i: usize, r_done: &[E], tau_r: &[E]) -> [E; 3] {
        let log_r = self.r_coeffs.len();
        let mut pref = self.a0;
        for i in 0..round_i {
            let x = r_done[i];
            let x2 = x * x;
            let x3 = x2 * x;
            pref += self.r_coeffs[i][0] * x
                + self.r_coeffs[i][1] * x2
                + self.r_coeffs[i][2] * x3;
        }
        let mut suf = E::ZERO;
        for i in (round_i + 1)..log_r {
            let cs = self.r_coeffs[i][0] + self.r_coeffs[i][1] + self.r_coeffs[i][2];
            suf += tau_r[i] * cs;
        }
        let mut k_sum = E::ZERO;
        for j in 0..BITGKR_LOG_K {
            k_sum += self.k_coeffs[j][0]
                + self.k_coeffs[j][1]
                + self.k_coeffs[j][2]
                + self.k_coeffs[j][3];
        }
        let base = (pref + suf).scale_fp(Fp::new(64)) + k_sum.scale_fp(Fp::new(32));
        let c1 = self.r_coeffs[round_i][0].scale_fp(Fp::new(64));
        let c2 = self.r_coeffs[round_i][1].scale_fp(Fp::new(64));
        let c3 = self.r_coeffs[round_i][2].scale_fp(Fp::new(64));
        let eval_at = |t: u32| -> E {
            let tf = Fp::new(t);
            let t2 = tf * tf;
            let t3 = t2 * tf;
            base + c1.scale_fp(tf) + c2.scale_fp(t2) + c3.scale_fp(t3)
        };
        [eval_at(0), eval_at(2), eval_at(3)]
    }

    /// Evaluate unweighted `g_R(t)` for `t ∈ {0, 2, 3, 4}` during `k`-round `round_j ∈ 0..6`.
    pub fn k_round_evals_0234(&self, round_j: usize, r_eval: &[E], k_done: &[E]) -> [E; 4] {
        let mut fixed = self.a0;
        for i in 0..self.r_coeffs.len() {
            let x = r_eval[i];
            let x2 = x * x;
            let x3 = x2 * x;
            fixed += self.r_coeffs[i][0] * x
                + self.r_coeffs[i][1] * x2
                + self.r_coeffs[i][2] * x3;
        }
        for j in 0..round_j {
            let x = k_done[j];
            let x2 = x * x;
            let x3 = x2 * x;
            let x4 = x2 * x2;
            fixed += self.k_coeffs[j][0] * x
                + self.k_coeffs[j][1] * x2
                + self.k_coeffs[j][2] * x3
                + self.k_coeffs[j][3] * x4;
        }
        let rem = BITGKR_LOG_K - 1 - round_j;
        let mult = Fp::new(1u32 << rem);
        let half_mult = if rem > 0 { Fp::new(1u32 << (rem - 1)) } else { Fp::ZERO };
        let mut suf = E::ZERO;
        for j in (round_j + 1)..BITGKR_LOG_K {
            suf += self.k_coeffs[j][0]
                + self.k_coeffs[j][1]
                + self.k_coeffs[j][2]
                + self.k_coeffs[j][3];
        }
        let base = fixed.scale_fp(mult) + suf.scale_fp(half_mult);
        let c1 = self.k_coeffs[round_j][0].scale_fp(mult);
        let c2 = self.k_coeffs[round_j][1].scale_fp(mult);
        let c3 = self.k_coeffs[round_j][2].scale_fp(mult);
        let c4 = self.k_coeffs[round_j][3].scale_fp(mult);
        let eval_at = |t: u32| -> E {
            let tf = Fp::new(t);
            let t2 = tf * tf;
            let t3 = t2 * tf;
            let t4 = t2 * t2;
            base + c1.scale_fp(tf) + c2.scale_fp(t2) + c3.scale_fp(t3) + c4.scale_fp(t4)
        };
        [eval_at(0), eval_at(2), eval_at(3), eval_at(4)]
    }

    pub fn eval_at(&self, r_eval: &[E], k_eval: &[E]) -> E {
        let mut acc = self.a0;
        for i in 0..self.r_coeffs.len() {
            let x = r_eval[i];
            let x2 = x * x;
            let x3 = x2 * x;
            acc += self.r_coeffs[i][0] * x
                + self.r_coeffs[i][1] * x2
                + self.r_coeffs[i][2] * x3;
        }
        for j in 0..BITGKR_LOG_K {
            let x = k_eval[j];
            let x2 = x * x;
            let x3 = x2 * x;
            let x4 = x2 * x2;
            acc += self.k_coeffs[j][0] * x
                + self.k_coeffs[j][1] * x2
                + self.k_coeffs[j][2] * x3
                + self.k_coeffs[j][3] * x4;
        }
        acc
    }
}

/// Sparse `(poly_idx, G)` linear terms for `lam_sum * S(R_A) + lam_eval * R_A(r_eval, k_eval)`.
pub fn sca_mask_linear_terms<E: ExtField>(
    layout: &ZkPolyLayout,
    start_slot: usize,
    tau_r: &[E],
    r_eval: &[E],
    k_eval: &[E],
    lam_sum: E,
    lam_eval: E,
) -> Vec<(usize, E)> {
    let log_r = tau_r.len();
    let mut basis = Vec::with_capacity(E::DEG);
    for b in 0..E::DEG {
        let mut c = [Fp::ZERO; 7];
        c[b] = Fp::ONE;
        basis.push(E::from_coeffs(&c[..E::DEG]));
    }
    let mut out = Vec::with_capacity(E::DEG * (1 + log_r * 3 + BITGKR_LOG_K * 4));
    let mut slot = start_slot;
    let mut push_ext = |w: E| {
        for &eb in &basis {
            out.push((layout.slot_to_poly_idx(slot), w * eb));
            slot += 1;
        }
    };
    let ls64 = lam_sum.scale_fp(Fp::new(64));
    let ls32 = lam_sum.scale_fp(Fp::new(32));
    push_ext(ls64 + lam_eval);
    for i in 0..log_r {
        let sp = ls64 * tau_r[i];
        let mut rp = r_eval[i];
        for _ in 0..3 {
            push_ext(sp + lam_eval * rp);
            rp *= r_eval[i];
        }
    }
    for j in 0..BITGKR_LOG_K {
        let mut kp = k_eval[j];
        for _ in 0..4 {
            push_ext(ls32 + lam_eval * kp);
            kp *= k_eval[j];
        }
    }
    out
}

/// Separable CFS17 mask for Sumcheck B (`scb_vars` vars, degree `9`).
pub struct ScbCfsMask<E: ExtField> {
    pub a0: E,
    pub coeffs: Vec<[E; 9]>,
}

impl<E: ExtField> Drop for ScbCfsMask<E> {
    fn drop(&mut self) {
        crate::rng::zeroize_ext(std::slice::from_mut(&mut self.a0));
        for row in &mut self.coeffs {
            crate::rng::zeroize_ext(row);
        }
    }
}

impl<E: ExtField> ScbCfsMask<E> {
    pub fn sample(scb_vars: usize, rng: &mut crate::rng::ZkRng) -> Self {
        let a0 = rng.next_ext::<E>();
        let coeffs = (0..scb_vars)
            .map(|_| std::array::from_fn(|_| rng.next_ext::<E>()))
            .collect();
        Self { a0, coeffs }
    }

    pub fn write_to_poly(&self, poly_w: &mut [Fp], layout: &ZkPolyLayout, start_slot: usize) {
        let mut slot = start_slot;
        let mut put = |v: E| {
            for &c in v.coeffs() {
                poly_w[layout.slot_to_poly_idx(slot)] = c;
                slot += 1;
            }
        };
        put(self.a0);
        for row in &self.coeffs {
            for &v in row {
                put(v);
            }
        }
    }

    pub fn hypercube_sum(&self) -> E {
        let scb_vars = self.coeffs.len();
        let pow_m = Fp::TWO.pow(scb_vars as u64);
        let pow_m1 = Fp::TWO.pow((scb_vars - 1) as u64);
        let mut cs = E::ZERO;
        for row in &self.coeffs {
            for &v in row {
                cs += v;
            }
        }
        self.a0.scale_fp(pow_m) + cs.scale_fp(pow_m1)
    }

    /// Evaluate unweighted `g_R(t)` for `t ∈ {0, 2, 3, ..., 9}` (9 points) during round `round_k ∈ 0..scb_vars`.
    pub fn round_evals_0_2to9(&self, round_k: usize, r_done: &[E]) -> [E; 9] {
        let scb_vars = self.coeffs.len();
        let mut fixed = self.a0;
        for i in 0..round_k {
            let x = r_done[i];
            let mut xp = x;
            for d in 0..9 {
                fixed += self.coeffs[i][d] * xp;
                xp *= x;
            }
        }
        let rem = scb_vars - 1 - round_k;
        let mult = Fp::new(1u32 << rem);
        let half_mult = if rem > 0 { Fp::new(1u32 << (rem - 1)) } else { Fp::ZERO };
        let mut suf = E::ZERO;
        for i in (round_k + 1)..scb_vars {
            for d in 0..9 {
                suf += self.coeffs[i][d];
            }
        }
        let base = fixed.scale_fp(mult) + suf.scale_fp(half_mult);
        let scaled_c: [E; 9] = std::array::from_fn(|d| self.coeffs[round_k][d].scale_fp(mult));
        let pts = [0u32, 2, 3, 4, 5, 6, 7, 8, 9];
        std::array::from_fn(|pi| {
            let t = Fp::new(pts[pi]);
            if pts[pi] == 0 {
                return base;
            }
            let mut acc = base;
            let mut tp = t;
            for d in 0..9 {
                acc += scaled_c[d].scale_fp(tp);
                tp *= t;
            }
            acc
        })
    }

    pub fn eval_at(&self, r_d: &[E]) -> E {
        let mut acc = self.a0;
        for i in 0..self.coeffs.len() {
            let x = r_d[i];
            let mut xp = x;
            for d in 0..9 {
                acc += self.coeffs[i][d] * xp;
                xp *= x;
            }
        }
        acc
    }
}

/// Sparse `(poly_idx, G)` linear terms for `lam_sum * S(R_B) + lam_eval * R_B(r_d)`.
pub fn scb_mask_linear_terms<E: ExtField>(
    layout: &ZkPolyLayout,
    start_slot: usize,
    r_d: &[E],
    lam_sum: E,
    lam_eval: E,
) -> Vec<(usize, E)> {
    let scb_vars = r_d.len();
    let mut basis = Vec::with_capacity(E::DEG);
    for b in 0..E::DEG {
        let mut c = [Fp::ZERO; 7];
        c[b] = Fp::ONE;
        basis.push(E::from_coeffs(&c[..E::DEG]));
    }
    let mut out = Vec::with_capacity(E::DEG * (1 + scb_vars * 9));
    let mut slot = start_slot;
    let mut push_ext = |w: E| {
        for &eb in &basis {
            out.push((layout.slot_to_poly_idx(slot), w * eb));
            slot += 1;
        }
    };
    let pow_m = Fp::TWO.pow(scb_vars as u64);
    let pow_m1 = Fp::TWO.pow((scb_vars - 1) as u64);
    push_ext(lam_sum.scale_fp(pow_m) + lam_eval);
    let sp = lam_sum.scale_fp(pow_m1);
    for i in 0..scb_vars {
        let mut rp = r_d[i];
        for _ in 0..9 {
            push_ext(sp + lam_eval * rp);
            rp *= r_d[i];
        }
    }
    out
}

/// Build the 64-entry bit weights `(W_t1, W_a, W_w)` for `24 + 24 + 16` limb alignment!
fn build_bit_weights<E: ExtField>(
    alpha_e: &[E; 3],
    alpha_a: &[E; 3],
    alpha_w: &[E; 3],
) -> ([E; BITGKR_N_BITS], [E; BITGKR_N_BITS], [E; BITGKR_N_BITS]) {
    let mut wt1 = [E::ZERO; BITGKR_N_BITS];
    let mut wa = [E::ZERO; BITGKR_N_BITS];
    let mut ww = [E::ZERO; BITGKR_N_BITS];
    for k in 0..BITGKR_N_BITS {
        let (limb, bit_in_limb) = if k < 24 {
            (0usize, k)
        } else if k < 48 {
            (1usize, k - 24)
        } else {
            (2usize, k - 48)
        };
        let p2 = Fp::new(1u32 << bit_in_limb);
        wt1[k] = (alpha_e[limb] + alpha_a[limb]).scale_fp(p2);
        wa[k] = alpha_a[limb].scale_fp(p2);
        ww[k] = alpha_w[limb].scale_fp(p2);
    }
    (wt1, wa, ww)
}

/// Accumulate `scale * M_rhs` (the RHS of all `1,888` SHA rows + `7` R1CS-verified blinding rows)
/// directly into a dense `m_priv: &mut [E]` array AND return `pub_rhs_total: E` (constant terms)!
pub fn accumulate_bitgkr_rhs_dense<E: ExtField>(
    sched: &ShaBitGkrSchedule,
    layout: &ZkPolyLayout,
    tau_r: &[E],
    alpha_e: &[E; 3],
    alpha_a: &[E; 3],
    alpha_w: &[E; 3],
    scale: E,
    m_priv: &mut [E],
) -> E {
    let eq_r = build_eq_table_pub(tau_r);
    let mut pub_rhs = E::ZERO;

    let mut add_eq = |eq: &RhsAddEq, is_256: bool, alphas: &[E; 3], er_unscaled: E| {
        if !eq.active {
            return;
        }
        let n_l = if is_256 { 2 } else { 3 };
        let w_u = [er_unscaled * alphas[0], er_unscaled * alphas[1], er_unscaled * alphas[2]];
        for l in 0..n_l {
            if eq.const_sub[l] != 0 {
                pub_rhs -= w_u[l].scale_fp(Fp::new(eq.const_sub[l]));
            }
        }
        let w = [scale * w_u[0], scale * w_u[1], scale * w_u[2]];
        for op in &eq.ops {
            match *op {
                RhsWordOp::Limbs3_64 { priv_slot, sign } => {
                    let s = priv_slot as usize;
                    let w0 = if sign >= 0 { w[0] } else { -w[0] };
                    let w1 = if sign >= 0 { w[1] } else { -w[1] };
                    let w2 = if sign >= 0 { w[2] } else { -w[2] };
                    for j in 0..8 {
                        let p8 = Fp::new(1u32 << (3 * j));
                        m_priv[layout.slot_to_poly_idx(s + j)] += w0.scale_fp(p8);
                        m_priv[layout.slot_to_poly_idx(s + 8 + j)] += w1.scale_fp(p8);
                    }
                    for j in 0..5 {
                        let p8 = Fp::new(1u32 << (3 * j));
                        m_priv[layout.slot_to_poly_idx(s + 16 + j)] += w2.scale_fp(p8);
                    }
                    m_priv[layout.slot_to_poly_idx(s + 21)] += w2.scale_fp(Fp::new(1u32 << 15));
                }
                RhsWordOp::Bytes64 { priv_slots, sign } => {
                    let w0 = if sign >= 0 { w[0] } else { -w[0] };
                    let w1 = if sign >= 0 { w[1] } else { -w[1] };
                    let w2 = if sign >= 0 { w[2] } else { -w[2] };
                    m_priv[layout.slot_to_poly_idx(priv_slots[0] as usize)] += w0;
                    m_priv[layout.slot_to_poly_idx(priv_slots[1] as usize)] += w0.scale_fp(Fp::new(256));
                    m_priv[layout.slot_to_poly_idx(priv_slots[2] as usize)] += w0.scale_fp(Fp::new(65536));
                    m_priv[layout.slot_to_poly_idx(priv_slots[3] as usize)] += w1;
                    m_priv[layout.slot_to_poly_idx(priv_slots[4] as usize)] += w1.scale_fp(Fp::new(256));
                    m_priv[layout.slot_to_poly_idx(priv_slots[5] as usize)] += w1.scale_fp(Fp::new(65536));
                    m_priv[layout.slot_to_poly_idx(priv_slots[6] as usize)] += w2;
                    m_priv[layout.slot_to_poly_idx(priv_slots[7] as usize)] += w2.scale_fp(Fp::new(256));
                }
                RhsWordOp::Limbs3_32 { priv_slot, sign } => {
                    let s = priv_slot as usize;
                    let w0 = if sign >= 0 { w[0] } else { -w[0] };
                    let w1 = if sign >= 0 { w[1] } else { -w[1] };
                    for j in 0..8 {
                        m_priv[layout.slot_to_poly_idx(s + j)] += w0.scale_fp(Fp::new(1u32 << (3 * j)));
                    }
                    m_priv[layout.slot_to_poly_idx(s + 8)] += w1;
                    m_priv[layout.slot_to_poly_idx(s + 9)] += w1.scale_fp(Fp::new(8));
                    m_priv[layout.slot_to_poly_idx(s + 10)] += w1.scale_fp(Fp::new(64));
                }
                RhsWordOp::Bytes32 { priv_slots, sign } => {
                    let w0 = if sign >= 0 { w[0] } else { -w[0] };
                    let w1 = if sign >= 0 { w[1] } else { -w[1] };
                    m_priv[layout.slot_to_poly_idx(priv_slots[0] as usize)] += w0;
                    m_priv[layout.slot_to_poly_idx(priv_slots[1] as usize)] += w0.scale_fp(Fp::new(256));
                    m_priv[layout.slot_to_poly_idx(priv_slots[2] as usize)] += w0.scale_fp(Fp::new(65536));
                    m_priv[layout.slot_to_poly_idx(priv_slots[3] as usize)] += w1;
                }
            }
        }
        let shifts: [u32; 3] = if is_256 { [1 << 24, 1 << 8, 0] } else { [1 << 24, 1 << 24, 1 << 16] };
        for l in 0..n_l {
            let p_idx = layout.slot_to_poly_idx(eq.carry_priv_slots[l] as usize);
            m_priv[p_idx] += w[l].scale_fp(Fp::new(shifts[l]));
            if l > 0 {
                let p_prev = layout.slot_to_poly_idx(eq.carry_priv_slots[l - 1] as usize);
                m_priv[p_prev] -= w[l];
            }
        }
    };

    for (r, row) in sched.rows.iter().enumerate() {
        let er_u = eq_r[r];
        add_eq(&row.eq_e, row.is_256, alpha_e, er_u);
        add_eq(&row.eq_a, row.is_256, alpha_a, er_u);
        add_eq(&row.eq_w, row.is_256, alpha_w, er_u);
    }

    // 7 R1CS-verified blinding rows at `r = blind_row_start..n_rows, k = 0`!
    let blind_row_start = sched.blind_row_start();
    let wt1_0 = alpha_e[0] + alpha_a[0];
    let wa_0 = alpha_a[0];
    let ww_0 = alpha_w[0];
    for (t, &(_, outs, _)) in sched.blind_rows.iter().enumerate() {
        let er = scale * eq_r[blind_row_start + t];
        m_priv[layout.slot_to_poly_idx(outs[0] as usize)] += er * wt1_0;
        m_priv[layout.slot_to_poly_idx(outs[1] as usize)] += er * wa_0;
        m_priv[layout.slot_to_poly_idx(outs[2] as usize)] += er * ww_0;
    }

    pub_rhs
}

/// Evaluate `M_rhs` dotted with `poly_w` directly (for prover target `s_rhs` in `O(rows)`!).
fn eval_bitgkr_rhs_on_poly<E: ExtField>(
    sched: &ShaBitGkrSchedule,
    layout: &ZkPolyLayout,
    poly_w: &[Fp],
    tau_r: &[E],
    alpha_e: &[E; 3],
    alpha_a: &[E; 3],
    alpha_w: &[E; 3],
) -> E {
    let eq_r = build_eq_table_pub(tau_r);
    let mut total = E::ZERO;
    let eval_eq = |eq: &RhsAddEq, is_256: bool| -> [Fp; 3] {
        if !eq.active {
            return [Fp::ZERO; 3];
        }
        let mut out = [Fp::ZERO; 3];
        let n_l = if is_256 { 2 } else { 3 };
        for l in 0..n_l {
            out[l] -= Fp::new(eq.const_sub[l]);
        }
        for op in &eq.ops {
            match *op {
                RhsWordOp::Limbs3_64 { priv_slot, sign } => {
                    let s = priv_slot as usize;
                    let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                    let mut a0 = Fp::ZERO;
                    let mut a1 = Fp::ZERO;
                    for j in 0..8 {
                        let p8 = Fp::new(1u32 << (3 * j));
                        a0 += poly_w[layout.slot_to_poly_idx(s + j)] * p8;
                        a1 += poly_w[layout.slot_to_poly_idx(s + 8 + j)] * p8;
                    }
                    let mut a2 = Fp::ZERO;
                    for j in 0..5 {
                        a2 += poly_w[layout.slot_to_poly_idx(s + 16 + j)] * Fp::new(1u32 << (3 * j));
                    }
                    a2 += poly_w[layout.slot_to_poly_idx(s + 21)] * Fp::new(1u32 << 15);
                    out[0] += sgn * a0;
                    out[1] += sgn * a1;
                    out[2] += sgn * a2;
                }
                RhsWordOp::Bytes64 { priv_slots, sign } => {
                    let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                    let a0 = poly_w[layout.slot_to_poly_idx(priv_slots[0] as usize)]
                        + poly_w[layout.slot_to_poly_idx(priv_slots[1] as usize)] * Fp::new(256)
                        + poly_w[layout.slot_to_poly_idx(priv_slots[2] as usize)] * Fp::new(65536);
                    let a1 = poly_w[layout.slot_to_poly_idx(priv_slots[3] as usize)]
                        + poly_w[layout.slot_to_poly_idx(priv_slots[4] as usize)] * Fp::new(256)
                        + poly_w[layout.slot_to_poly_idx(priv_slots[5] as usize)] * Fp::new(65536);
                    let a2 = poly_w[layout.slot_to_poly_idx(priv_slots[6] as usize)]
                        + poly_w[layout.slot_to_poly_idx(priv_slots[7] as usize)] * Fp::new(256);
                    out[0] += sgn * a0;
                    out[1] += sgn * a1;
                    out[2] += sgn * a2;
                }
                RhsWordOp::Limbs3_32 { priv_slot, sign } => {
                    let s = priv_slot as usize;
                    let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                    let mut a0 = Fp::ZERO;
                    for j in 0..8 {
                        a0 += poly_w[layout.slot_to_poly_idx(s + j)] * Fp::new(1u32 << (3 * j));
                    }
                    let a1 = poly_w[layout.slot_to_poly_idx(s + 8)]
                        + poly_w[layout.slot_to_poly_idx(s + 9)] * Fp::new(8)
                        + poly_w[layout.slot_to_poly_idx(s + 10)] * Fp::new(64);
                    out[0] += sgn * a0;
                    out[1] += sgn * a1;
                }
                RhsWordOp::Bytes32 { priv_slots, sign } => {
                    let sgn = if sign >= 0 { Fp::ONE } else { -Fp::ONE };
                    let a0 = poly_w[layout.slot_to_poly_idx(priv_slots[0] as usize)]
                        + poly_w[layout.slot_to_poly_idx(priv_slots[1] as usize)] * Fp::new(256)
                        + poly_w[layout.slot_to_poly_idx(priv_slots[2] as usize)] * Fp::new(65536);
                    let a1 = poly_w[layout.slot_to_poly_idx(priv_slots[3] as usize)];
                    out[0] += sgn * a0;
                    out[1] += sgn * a1;
                }
            }
        }
        let shifts: [u32; 3] = if is_256 { [1 << 24, 1 << 8, 0] } else { [1 << 24, 1 << 24, 1 << 16] };
        for l in 0..n_l {
            out[l] += poly_w[layout.slot_to_poly_idx(eq.carry_priv_slots[l] as usize)] * Fp::new(shifts[l]);
            if l > 0 {
                out[l] -= poly_w[layout.slot_to_poly_idx(eq.carry_priv_slots[l - 1] as usize)];
            }
        }
        out
    };

    for (r, row) in sched.rows.iter().enumerate() {
        let er = eq_r[r];
        let re = eval_eq(&row.eq_e, row.is_256);
        let ra = eval_eq(&row.eq_a, row.is_256);
        let rw = eval_eq(&row.eq_w, row.is_256);
        let mut row_v = E::ZERO;
        for l in 0..3 {
            if re[l] != Fp::ZERO { row_v += alpha_e[l].scale_fp(re[l]); }
            if ra[l] != Fp::ZERO { row_v += alpha_a[l].scale_fp(ra[l]); }
            if rw[l] != Fp::ZERO { row_v += alpha_w[l].scale_fp(rw[l]); }
        }
        total += er * row_v;
    }

    let blind_row_start = sched.blind_row_start();
    let wt1_0 = alpha_e[0] + alpha_a[0];
    let wa_0 = alpha_a[0];
    let ww_0 = alpha_w[0];
    for (t, &(_, outs, _)) in sched.blind_rows.iter().enumerate() {
        let er = eq_r[blind_row_start + t];
        let g_t1 = poly_w[layout.slot_to_poly_idx(outs[0] as usize)];
        let g_a = poly_w[layout.slot_to_poly_idx(outs[1] as usize)];
        let g_w = poly_w[layout.slot_to_poly_idx(outs[2] as usize)];
        total += er * (wt1_0.scale_fp(g_t1) + wa_0.scale_fp(g_a) + ww_0.scale_fp(g_w));
    }

    total
}

/// Precomputed compact per-word bit-stream weights linking `sum_s gamma_s * c[s]` to `D[0..2^17)`.
pub struct BitStreamWeights<E: ExtField> {
    pub pub_const: E,
    // 5 bit profiles of length 64 for SHA-512 & length 32 for SHA-256
    pub bw512: [[E; 64]; 5],
    pub bw256: [[E; 32]; 5],
    // Per-word accumulated row weights (`[id, s1, s0, w15, w2]`)
    pub wt512: Vec<[E; 5]>,
    pub wt256: Vec<[E; 5]>,
    // Blinding rows weight `eq_r[2041+t] * eq_k[0]`
    pub blind_row_w: [E; 7],
    pub gamma_s: [E; BITGKR_NUM_STREAMS],
}

pub fn compute_bit_stream_weights<E: ExtField>(
    sched: &ShaBitGkrSchedule,
    r_eval: &[E],
    k_eval: &[E],
    gamma_s: &[E; BITGKR_NUM_STREAMS],
) -> BitStreamWeights<E> {
    let eq_r = build_eq_table_pub(r_eval);
    let eq_k = build_eq_table_pub(k_eval);

    let mut bw512 = [[E::ZERO; 64]; 5];
    for b in 0..64 {
        bw512[0][b] = eq_k[b];
        bw512[1][b] = gamma_s[0] * eq_k[(b + 64 - 14) & 63]
            + gamma_s[1] * eq_k[(b + 64 - 18) & 63]
            + gamma_s[2] * eq_k[(b + 64 - 41) & 63];
        bw512[2][b] = gamma_s[6] * eq_k[(b + 64 - 28) & 63]
            + gamma_s[7] * eq_k[(b + 64 - 34) & 63]
            + gamma_s[8] * eq_k[(b + 64 - 39) & 63];
        bw512[3][b] = gamma_s[12] * eq_k[(b + 64 - 1) & 63]
            + gamma_s[13] * eq_k[(b + 64 - 8) & 63]
            + if b >= 7 { gamma_s[14] * eq_k[b - 7] } else { E::ZERO };
        bw512[4][b] = gamma_s[15] * eq_k[(b + 64 - 19) & 63]
            + gamma_s[16] * eq_k[(b + 64 - 61) & 63]
            + if b >= 6 { gamma_s[17] * eq_k[b - 6] } else { E::ZERO };
    }

    let mut bw256 = [[E::ZERO; 32]; 5];
    for b in 0..32 {
        bw256[0][b] = eq_k[b];
        bw256[1][b] = gamma_s[0] * eq_k[(b + 32 - 6) & 31]
            + gamma_s[1] * eq_k[(b + 32 - 11) & 31]
            + gamma_s[2] * eq_k[(b + 32 - 25) & 31];
        bw256[2][b] = gamma_s[6] * eq_k[(b + 32 - 2) & 31]
            + gamma_s[7] * eq_k[(b + 32 - 13) & 31]
            + gamma_s[8] * eq_k[(b + 32 - 22) & 31];
        bw256[3][b] = gamma_s[12] * eq_k[(b + 32 - 7) & 31]
            + gamma_s[13] * eq_k[(b + 32 - 18) & 31]
            + if b >= 3 { gamma_s[14] * eq_k[b - 3] } else { E::ZERO };
        bw256[4][b] = gamma_s[15] * eq_k[(b + 32 - 17) & 31]
            + gamma_s[16] * eq_k[(b + 32 - 19) & 31]
            + if b >= 10 { gamma_s[17] * eq_k[b - 10] } else { E::ZERO };
    }

    let mut wt512 = vec![[E::ZERO; 5]; sched.words512_priv_start.len()];
    let mut wt256 = vec![[E::ZERO; 5]; sched.words256_priv_start.len()];
    let mut pub_const = E::ZERO;

    let mut add_ref = |wr: BitWordRef, is_256: bool, prof: usize, w: E| {
        match wr {
            BitWordRef::Zero => {}
            BitWordRef::Const(val) => {
                if is_256 {
                    let mut v = val as u32;
                    let mut acc = E::ZERO;
                    while v != 0 {
                        let bit = v.trailing_zeros() as usize;
                        acc += bw256[prof][bit];
                        v &= v - 1;
                    }
                    pub_const += w * acc;
                } else {
                    let mut v = val;
                    let mut acc = E::ZERO;
                    while v != 0 {
                        let bit = v.trailing_zeros() as usize;
                        acc += bw512[prof][bit];
                        v &= v - 1;
                    }
                    pub_const += w * acc;
                }
            }
            BitWordRef::Dyn512(idx) => {
                wt512[idx as usize][prof] += w;
            }
            BitWordRef::Dyn256(idx) => {
                wt256[idx as usize][prof] += w;
            }
        }
    };

    for (r, row) in sched.rows.iter().enumerate() {
        let er = eq_r[r];
        let i256 = row.is_256;
        // e enters s1 (prof 1) and id (gamma_3, prof 0)
        add_ref(row.e, i256, 1, er);
        add_ref(row.e, i256, 0, er * gamma_s[3]);
        add_ref(row.f, i256, 0, er * gamma_s[4]);
        add_ref(row.g, i256, 0, er * gamma_s[5]);
        // a enters s0 (prof 2) and id (gamma_9, prof 0)
        add_ref(row.a, i256, 2, er);
        add_ref(row.a, i256, 0, er * gamma_s[9]);
        add_ref(row.b, i256, 0, er * gamma_s[10]);
        add_ref(row.c, i256, 0, er * gamma_s[11]);
        // w15 (prof 3), w2 (prof 4)
        add_ref(row.w15, i256, 3, er);
        add_ref(row.w2, i256, 4, er);
    }

    let blind_row_start = sched.blind_row_start();
    let blind_row_w: [E; 7] = std::array::from_fn(|t| eq_r[blind_row_start + t] * eq_k[0]);

    BitStreamWeights {
        pub_const,
        bw512,
        bw256,
        wt512,
        wt256,
        blind_row_w,
        gamma_s: *gamma_s,
    }
}

/// Output of the Bit-GKR prover (both wire elements and linear claims to fold into WHIR Round 0!).
pub struct BitGkrProveOut<E: ExtField> {
    pub wire_elems: Vec<E>,
    pub tau_r: Vec<E>,
    pub alpha_e: [E; 3],
    pub alpha_a: [E; 3],
    pub alpha_w: [E; 3],
    pub rho_a: E,
    pub s_masked_a: E,
    pub r_eval: Vec<E>,
    pub k_eval: Vec<E>,
    pub v_ma: E,
    pub bsw: BitStreamWeights<E>,
    pub sum_gamma_c: E,
    pub rho_b: E,
    pub s_masked_b: E,
    pub r_d: Vec<E>,
    pub v_d: E,
    pub v_mb: E,
}

/// Complete 18-Core Parallel Bit-GKR Prover (Sumcheck A + Sumcheck B)!
pub fn prove_sha_bitgkr<E: ExtField>(
    sched: &ShaBitGkrSchedule,
    layout: &ZkPolyLayout,
    poly_w: &[Fp],
    mask_sca: &ScaCfsMask<E>,
    mask_scb: &ScbCfsMask<E>,
    sc9_t: u64,
    sc5_t: u64,
    sc2_gkr_t: u64,
    tr: &mut Transcript,
) -> BitGkrProveOut<E> {
    let nt = num_threads();
    let log_r = sched.log_r();
    let n_rows = sched.n_rows();
    let blind_row_start = sched.blind_row_start();
    let scb_vars = sched.scb_vars();
    let n_d = sched.n_d();
    let d_blind_start = sched.d_blind_start();
    let mut wire = Vec::with_capacity(sched.wire_ext_len());

    // =========================================================================
    // 1. SUMCHECK A (`log_r` r-vars Gruen eq-factored deg-3 + 6 k-vars deg-4)
    // =========================================================================
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let tau_r: Vec<E> = (0..log_r).map(|_| tr.challenge_ext_nonzero::<E>()).collect();
    let alpha_e: [E; 3] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let alpha_a: [E; 3] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let alpha_w: [E; 3] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let rho_a = tr.challenge_ext::<E>();

    let s_rhs = eval_bitgkr_rhs_on_poly(sched, layout, poly_w, &tau_r, &alpha_e, &alpha_a, &alpha_w);
    let s_ma = mask_sca.partial_eq_sum(&tau_r);
    let s_masked_a = s_rhs + rho_a * s_ma;
    wire.push(s_masked_a);
    tr.absorb_ext(0x70, s_masked_a);

    let (w_t1, w_a, w_w) = build_bit_weights(&alpha_e, &alpha_a, &alpha_w);

    // Reconstruct u64 / u32 word values from poly_w for fast bit-stream table construction
    let w512_u64: Vec<u64> = sched
        .words512_priv_start
        .iter()
        .map(|&s| {
            let mut val = 0u64;
            for l in 0..22usize {
                val |= (poly_w[layout.slot_to_poly_idx(s as usize + l)].0 as u64) << (3 * l);
            }
            val
        })
        .collect();
    let w256_u32: Vec<u32> = sched
        .words256_priv_start
        .iter()
        .map(|&s| {
            let mut val = 0u32;
            for l in 0..11usize {
                val |= poly_w[layout.slot_to_poly_idx(s as usize + l)].0 << (3 * l);
            }
            val
        })
        .collect();

    // Build all 18 base-field bit-stream tables of length `64 * n_rows` indexed as `(k << log_r) | r`!
    let mut streams_fp: [Vec<Fp>; BITGKR_NUM_STREAMS] =
        std::array::from_fn(|_| vec![Fp::ZERO; BITGKR_N_BITS * n_rows]);

    let eval_wref = |wr: BitWordRef| -> u64 {
        match wr {
            BitWordRef::Zero => 0,
            BitWordRef::Const(v) => v,
            BitWordRef::Dyn512(idx) => w512_u64[idx as usize],
            BitWordRef::Dyn256(idx) => w256_u32[idx as usize] as u64,
        }
    };
    for (r, row) in sched.rows.iter().enumerate() {
        let ev = eval_wref(row.e);
        let fv = eval_wref(row.f);
        let gv = eval_wref(row.g);
        let av = eval_wref(row.a);
        let bv = eval_wref(row.b);
        let cv = eval_wref(row.c);
        let w15v = eval_wref(row.w15);
        let w2v = eval_wref(row.w2);
        if row.is_256 {
            let (e, f, g, a, b, c, w15, w2) = (
                ev as u32, fv as u32, gv as u32, av as u32, bv as u32, cv as u32, w15v as u32, w2v as u32,
            );
            let words18: [u32; 18] = [
                e.rotate_right(6), e.rotate_right(11), e.rotate_right(25), e, f, g,
                a.rotate_right(2), a.rotate_right(13), a.rotate_right(22), a, b, c,
                w15.rotate_right(7), w15.rotate_right(18), w15 >> 3,
                w2.rotate_right(17), w2.rotate_right(19), w2 >> 10,
            ];
            for s in 0..18 {
                let mut v = words18[s];
                while v != 0 {
                    let k = v.trailing_zeros() as usize;
                    streams_fp[s][(k << log_r) | r] = Fp::ONE;
                    v &= v - 1;
                }
            }
        } else {
            let words18: [u64; 18] = [
                ev.rotate_right(14), ev.rotate_right(18), ev.rotate_right(41), ev, fv, gv,
                av.rotate_right(28), av.rotate_right(34), av.rotate_right(39), av, bv, cv,
                w15v.rotate_right(1), w15v.rotate_right(8), w15v >> 7,
                w2v.rotate_right(19), w2v.rotate_right(61), w2v >> 6,
            ];
            for s in 0..18 {
                let mut v = words18[s];
                while v != 0 {
                    let k = v.trailing_zeros() as usize;
                    streams_fp[s][(k << log_r) | r] = Fp::ONE;
                    v &= v - 1;
                }
            }
        }
    }
    // 7 R1CS-verified blinding rows at `r = blind_row_start..n_rows, k = 0`
    for (t, &(u_priv, _, _)) in sched.blind_rows.iter().enumerate() {
        let r = blind_row_start + t;
        for s in 0..18 {
            streams_fp[s][r] = poly_w[layout.slot_to_poly_idx(u_priv[s] as usize)];
        }
    }

    let eq_suf_r = build_eq_suffix_tables_pub(&tau_r);
    let mut r_eval: Vec<E> = Vec::with_capacity(log_r);
    let mut cur_sum_a = s_masked_a;

    // Round 0 of `r`: base-field `Fp` streams!
    let mut streams_ext: [Vec<E>; BITGKR_NUM_STREAMS] = {
        let half_r = n_rows / 2;
        let eq0 = &eq_suf_r[0];
        let s_ref = &streams_fp;
        let (mut h0, mut h2, mut h3) = thread::scope(|sc| {
            let k_chunk = (BITGKR_N_BITS + nt - 1) / nt;
            let handles: Vec<_> = (0..nt)
                .map(|tid| {
                    let k_lo = tid * k_chunk;
                    let k_hi = ((tid + 1) * k_chunk).min(BITGKR_N_BITS);
                    sc.spawn(move || {
                        let (mut a0, mut a2, mut a3) = (E::ZERO, E::ZERO, E::ZERO);
                        for k in k_lo..k_hi {
                            let k_off = k << log_r;
                            let mut s0_t1 = E::ZERO; let mut s2_t1 = E::ZERO; let mut s3_t1 = E::ZERO;
                            let mut s0_a = E::ZERO;  let mut s2_a = E::ZERO;  let mut s3_a = E::ZERO;
                            let mut s0_w = E::ZERO;  let mut s2_w = E::ZERO;  let mut s3_w = E::ZERO;
                            for j in 0..half_r {
                                let idx0 = k_off + 2 * j;
                                let idx1 = idx0 + 1;
                                let e = eq0[j];
                                let mut v0 = [Fp::ZERO; 18];
                                let mut v1 = [Fp::ZERO; 18];
                                for s in 0..18 {
                                    v0[s] = s_ref[s][idx0];
                                    v1[s] = s_ref[s][idx1];
                                }
                                // t = 0
                                let gt1_0 = gate_xor3_fp(v0[0], v0[1], v0[2]) + gate_ch_fp(v0[3], v0[4], v0[5]);
                                let ga_0 = gate_xor3_fp(v0[6], v0[7], v0[8]) + gate_maj_fp(v0[9], v0[10], v0[11]);
                                let gw_0 = gate_xor3_fp(v0[12], v0[13], v0[14]) + gate_xor3_fp(v0[15], v0[16], v0[17]);
                                if gt1_0 != Fp::ZERO { s0_t1 += e.scale_fp(gt1_0); }
                                if ga_0 != Fp::ZERO { s0_a += e.scale_fp(ga_0); }
                                if gw_0 != Fp::ZERO { s0_w += e.scale_fp(gw_0); }
                                // t = 2: 2*v1 - v0, t = 3: 3*v1 - 2*v0
                                let mut v2 = [Fp::ZERO; 18];
                                let mut v3 = [Fp::ZERO; 18];
                                for s in 0..18 {
                                    let d = v1[s] - v0[s];
                                    v2[s] = v1[s] + d;
                                    v3[s] = v2[s] + d;
                                }
                                let gt1_2 = gate_xor3_fp(v2[0], v2[1], v2[2]) + gate_ch_fp(v2[3], v2[4], v2[5]);
                                let ga_2 = gate_xor3_fp(v2[6], v2[7], v2[8]) + gate_maj_fp(v2[9], v2[10], v2[11]);
                                let gw_2 = gate_xor3_fp(v2[12], v2[13], v2[14]) + gate_xor3_fp(v2[15], v2[16], v2[17]);
                                if gt1_2 != Fp::ZERO { s2_t1 += e.scale_fp(gt1_2); }
                                if ga_2 != Fp::ZERO { s2_a += e.scale_fp(ga_2); }
                                if gw_2 != Fp::ZERO { s2_w += e.scale_fp(gw_2); }

                                let gt1_3 = gate_xor3_fp(v3[0], v3[1], v3[2]) + gate_ch_fp(v3[3], v3[4], v3[5]);
                                let ga_3 = gate_xor3_fp(v3[6], v3[7], v3[8]) + gate_maj_fp(v3[9], v3[10], v3[11]);
                                let gw_3 = gate_xor3_fp(v3[12], v3[13], v3[14]) + gate_xor3_fp(v3[15], v3[16], v3[17]);
                                if gt1_3 != Fp::ZERO { s3_t1 += e.scale_fp(gt1_3); }
                                if ga_3 != Fp::ZERO { s3_a += e.scale_fp(ga_3); }
                                if gw_3 != Fp::ZERO { s3_w += e.scale_fp(gw_3); }
                            }
                            a0 += w_t1[k] * s0_t1 + w_a[k] * s0_a + w_w[k] * s0_w;
                            a2 += w_t1[k] * s2_t1 + w_a[k] * s2_a + w_w[k] * s2_w;
                            a3 += w_t1[k] * s3_t1 + w_a[k] * s3_a + w_w[k] * s3_w;
                        }
                        (a0, a2, a3)
                    })
                })
                .collect();
            let mut tot = (E::ZERO, E::ZERO, E::ZERO);
            for h in handles {
                let x = h.join().unwrap();
                tot.0 += x.0; tot.1 += x.1; tot.2 += x.2;
            }
            tot
        });
        let rm0 = mask_sca.r_round_evals_023(0, &r_eval, &tau_r);
        h0 += rho_a * rm0[0];
        h2 += rho_a * rm0[1];
        h3 += rho_a * rm0[2];
        let h1 = (cur_sum_a - (E::ONE - tau_r[0]) * h0) * tau_r[0].inv();
        wire.push(h0); wire.push(h2); wire.push(h3);
        tr.absorb_ext(0x71, h0);
        tr.absorb_ext(0x72, h2);
        tr.absorb_ext(0x73, h3);
        if sc5_t > 1 {
            tr.sks_stretch(sc5_t, 1);
        }
        let r0 = tr.challenge_ext::<E>();
        r_eval.push(r0);
        cur_sum_a = eval_deg_n_pub(&[h0, h1, h2, h3], r0);

        std::array::from_fn(|s| fold_fp_to_ext_vec_pub(&streams_fp[s], r0))
    };
    drop(streams_fp);

    // Remaining `log_r - 1` `r`-rounds (`round_i = 1..log_r`), folding LSB `r` inside each `k`-slice!
    for round_i in 1..log_r {
        let cur_r_len = 1usize << (log_r - round_i);
        let half_r = cur_r_len / 2;
        let eq_s = &eq_suf_r[round_i];
        let s_ref = &streams_ext;
        let (mut h0, mut h2, mut h3) = if BITGKR_N_BITS * half_r >= 2048 {
            thread::scope(|sc| {
                let k_chunk = (BITGKR_N_BITS + nt - 1) / nt;
                let handles: Vec<_> = (0..nt)
                    .map(|tid| {
                        let k_lo = tid * k_chunk;
                        let k_hi = ((tid + 1) * k_chunk).min(BITGKR_N_BITS);
                        sc.spawn(move || {
                            let (mut a0, mut a2, mut a3) = (E::ZERO, E::ZERO, E::ZERO);
                            for k in k_lo..k_hi {
                                let k_off = k * cur_r_len;
                                let (mut s0_t1, mut s2_t1, mut s3_t1) = (E::ZERO, E::ZERO, E::ZERO);
                                let (mut s0_a, mut s2_a, mut s3_a) = (E::ZERO, E::ZERO, E::ZERO);
                                let (mut s0_w, mut s2_w, mut s3_w) = (E::ZERO, E::ZERO, E::ZERO);
                                for j in 0..half_r {
                                    let idx0 = k_off + 2 * j;
                                    let idx1 = idx0 + 1;
                                    let e = eq_s[j];
                                    let mut v0 = [E::ZERO; 18];
                                    let mut v2 = [E::ZERO; 18];
                                    let mut v3 = [E::ZERO; 18];
                                    for s in 0..18 {
                                        let a = s_ref[s][idx0];
                                        let b = s_ref[s][idx1];
                                        let d = b - a;
                                        v0[s] = a;
                                        v2[s] = b + d;
                                        v3[s] = v2[s] + d;
                                    }
                                    s0_t1 += e * (gate_xor3_ext(v0[0], v0[1], v0[2]) + gate_ch_ext(v0[3], v0[4], v0[5]));
                                    s0_a += e * (gate_xor3_ext(v0[6], v0[7], v0[8]) + gate_maj_ext(v0[9], v0[10], v0[11]));
                                    s0_w += e * (gate_xor3_ext(v0[12], v0[13], v0[14]) + gate_xor3_ext(v0[15], v0[16], v0[17]));

                                    s2_t1 += e * (gate_xor3_ext(v2[0], v2[1], v2[2]) + gate_ch_ext(v2[3], v2[4], v2[5]));
                                    s2_a += e * (gate_xor3_ext(v2[6], v2[7], v2[8]) + gate_maj_ext(v2[9], v2[10], v2[11]));
                                    s2_w += e * (gate_xor3_ext(v2[12], v2[13], v2[14]) + gate_xor3_ext(v2[15], v2[16], v2[17]));

                                    s3_t1 += e * (gate_xor3_ext(v3[0], v3[1], v3[2]) + gate_ch_ext(v3[3], v3[4], v3[5]));
                                    s3_a += e * (gate_xor3_ext(v3[6], v3[7], v3[8]) + gate_maj_ext(v3[9], v3[10], v3[11]));
                                    s3_w += e * (gate_xor3_ext(v3[12], v3[13], v3[14]) + gate_xor3_ext(v3[15], v3[16], v3[17]));
                                }
                                a0 += w_t1[k] * s0_t1 + w_a[k] * s0_a + w_w[k] * s0_w;
                                a2 += w_t1[k] * s2_t1 + w_a[k] * s2_a + w_w[k] * s2_w;
                                a3 += w_t1[k] * s3_t1 + w_a[k] * s3_a + w_w[k] * s3_w;
                            }
                            (a0, a2, a3)
                        })
                    })
                    .collect();
                let mut tot = (E::ZERO, E::ZERO, E::ZERO);
                for h in handles {
                    let x = h.join().unwrap();
                    tot.0 += x.0; tot.1 += x.1; tot.2 += x.2;
                }
                tot
            })
        } else {
            let (mut a0, mut a2, mut a3) = (E::ZERO, E::ZERO, E::ZERO);
            for k in 0..BITGKR_N_BITS {
                let k_off = k * cur_r_len;
                let (mut s0_t1, mut s2_t1, mut s3_t1) = (E::ZERO, E::ZERO, E::ZERO);
                let (mut s0_a, mut s2_a, mut s3_a) = (E::ZERO, E::ZERO, E::ZERO);
                let (mut s0_w, mut s2_w, mut s3_w) = (E::ZERO, E::ZERO, E::ZERO);
                for j in 0..half_r {
                    let idx0 = k_off + 2 * j;
                    let idx1 = idx0 + 1;
                    let e = eq_s[j];
                    let mut v0 = [E::ZERO; 18];
                    let mut v2 = [E::ZERO; 18];
                    let mut v3 = [E::ZERO; 18];
                    for s in 0..18 {
                        let a = s_ref[s][idx0];
                        let b = s_ref[s][idx1];
                        let d = b - a;
                        v0[s] = a;
                        v2[s] = b + d;
                        v3[s] = v2[s] + d;
                    }
                    s0_t1 += e * (gate_xor3_ext(v0[0], v0[1], v0[2]) + gate_ch_ext(v0[3], v0[4], v0[5]));
                    s0_a += e * (gate_xor3_ext(v0[6], v0[7], v0[8]) + gate_maj_ext(v0[9], v0[10], v0[11]));
                    s0_w += e * (gate_xor3_ext(v0[12], v0[13], v0[14]) + gate_xor3_ext(v0[15], v0[16], v0[17]));

                    s2_t1 += e * (gate_xor3_ext(v2[0], v2[1], v2[2]) + gate_ch_ext(v2[3], v2[4], v2[5]));
                    s2_a += e * (gate_xor3_ext(v2[6], v2[7], v2[8]) + gate_maj_ext(v2[9], v2[10], v2[11]));
                    s2_w += e * (gate_xor3_ext(v2[12], v2[13], v2[14]) + gate_xor3_ext(v2[15], v2[16], v2[17]));

                    s3_t1 += e * (gate_xor3_ext(v3[0], v3[1], v3[2]) + gate_ch_ext(v3[3], v3[4], v3[5]));
                    s3_a += e * (gate_xor3_ext(v3[6], v3[7], v3[8]) + gate_maj_ext(v3[9], v3[10], v3[11]));
                    s3_w += e * (gate_xor3_ext(v3[12], v3[13], v3[14]) + gate_xor3_ext(v3[15], v3[16], v3[17]));
                }
                a0 += w_t1[k] * s0_t1 + w_a[k] * s0_a + w_w[k] * s0_w;
                a2 += w_t1[k] * s2_t1 + w_a[k] * s2_a + w_w[k] * s2_w;
                a3 += w_t1[k] * s3_t1 + w_a[k] * s3_a + w_w[k] * s3_w;
            }
            (a0, a2, a3)
        };
        let rm = mask_sca.r_round_evals_023(round_i, &r_eval, &tau_r);
        h0 += rho_a * rm[0];
        h2 += rho_a * rm[1];
        h3 += rho_a * rm[2];
        let h1 = (cur_sum_a - (E::ONE - tau_r[round_i]) * h0) * tau_r[round_i].inv();
        wire.push(h0); wire.push(h2); wire.push(h3);
        tr.absorb_ext(0x71, h0);
        tr.absorb_ext(0x72, h2);
        tr.absorb_ext(0x73, h3);
        if sc5_t > 1 {
            tr.sks_stretch(sc5_t, 1);
        }
        let ri = tr.challenge_ext::<E>();
        r_eval.push(ri);
        cur_sum_a = eval_deg_n_pub(&[h0, h1, h2, h3], ri);
        for s in 0..18 {
            streams_ext[s] = fold_ext_vec_pub(&streams_ext[s], ri);
        }
    }

    // Now every `streams_ext[s]` has length 64 (`k = 0..64`)!
    // Unweighted `6`-round degree-4 sumcheck over `k_0 .. k_5`:
    let mut wt1_v = w_t1.to_vec();
    let mut wa_v = w_a.to_vec();
    let mut ww_v = w_w.to_vec();
    let mut k_eval: Vec<E> = Vec::with_capacity(BITGKR_LOG_K);
    for round_j in 0..BITGKR_LOG_K {
        let half_k = wt1_v.len() / 2;
        let mut g_pts = [E::ZERO; 4]; // t = 0, 2, 3, 4
        let ts = [0u32, 2, 3, 4];
        for j in 0..half_k {
            let wt1_0 = wt1_v[2 * j]; let wt1_d = wt1_v[2 * j + 1] - wt1_0;
            let wa_0 = wa_v[2 * j];   let wa_d = wa_v[2 * j + 1] - wa_0;
            let ww_0 = ww_v[2 * j];   let ww_d = ww_v[2 * j + 1] - ww_0;
            let mut s0 = [E::ZERO; 18];
            let mut sd = [E::ZERO; 18];
            for s in 0..18 {
                s0[s] = streams_ext[s][2 * j];
                sd[s] = streams_ext[s][2 * j + 1] - s0[s];
            }
            for (pi, &t_u32) in ts.iter().enumerate() {
                let tf = Fp::new(t_u32);
                let wt1_t = wt1_0 + wt1_d.scale_fp(tf);
                let wa_t = wa_0 + wa_d.scale_fp(tf);
                let ww_t = ww_0 + ww_d.scale_fp(tf);
                let v: [E; 18] = std::array::from_fn(|s| s0[s] + sd[s].scale_fp(tf));
                let gt1 = gate_xor3_ext(v[0], v[1], v[2]) + gate_ch_ext(v[3], v[4], v[5]);
                let ga = gate_xor3_ext(v[6], v[7], v[8]) + gate_maj_ext(v[9], v[10], v[11]);
                let gw = gate_xor3_ext(v[12], v[13], v[14]) + gate_xor3_ext(v[15], v[16], v[17]);
                g_pts[pi] += wt1_t * gt1 + wa_t * ga + ww_t * gw;
            }
        }
        let rm = mask_sca.k_round_evals_0234(round_j, &r_eval, &k_eval);
        for pi in 0..4 {
            g_pts[pi] += rho_a * rm[pi];
        }
        let g1 = cur_sum_a - g_pts[0];
        for pi in 0..4 {
            wire.push(g_pts[pi]);
            tr.absorb_ext(0x74 + (pi as u8), g_pts[pi]);
        }
        if sc5_t > 1 {
            tr.sks_stretch(sc5_t, 1);
        }
        let kj = tr.challenge_ext::<E>();
        k_eval.push(kj);
        cur_sum_a = eval_deg_n_pub(&[g_pts[0], g1, g_pts[1], g_pts[2], g_pts[3]], kj);
        wt1_v = fold_ext_vec_pub(&wt1_v, kj);
        wa_v = fold_ext_vec_pub(&wa_v, kj);
        ww_v = fold_ext_vec_pub(&ww_v, kj);
        for s in 0..18 {
            streams_ext[s] = fold_ext_vec_pub(&streams_ext[s], kj);
        }
    }

    let claims_c: [E; BITGKR_NUM_STREAMS] = std::array::from_fn(|s| streams_ext[s][0]);
    let v_ma = mask_sca.eval_at(&r_eval, &k_eval);
    #[cfg(debug_assertions)]
    {
        let gt1 = gate_xor3_ext(claims_c[0], claims_c[1], claims_c[2])
            + gate_ch_ext(claims_c[3], claims_c[4], claims_c[5]);
        let ga = gate_xor3_ext(claims_c[6], claims_c[7], claims_c[8])
            + gate_maj_ext(claims_c[9], claims_c[10], claims_c[11]);
        let gw = gate_xor3_ext(claims_c[12], claims_c[13], claims_c[14])
            + gate_xor3_ext(claims_c[15], claims_c[16], claims_c[17]);
        let chk = wt1_v[0] * gt1 + wa_v[0] * ga + ww_v[0] * gw + rho_a * v_ma;
        assert_eq!(chk, cur_sum_a, "Bit-GKR Sumcheck A final check failed!");
    }
    for s in 0..BITGKR_NUM_STREAMS {
        wire.push(claims_c[s]);
        tr.absorb_ext(0x78, claims_c[s]);
    }
    wire.push(v_ma);
    tr.absorb_ext(0x79, v_ma);

    // =========================================================================
    // 2. SUMCHECK B (`17` `d`-vars, deg-9: `L_b1 * b1(x) + L_b2 * b2(x) + rho_r8 * eq * range8(x)`)
    // =========================================================================
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let gamma_s: [E; BITGKR_NUM_STREAMS] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let tau_d: Vec<E> = (0..scb_vars).map(|_| tr.challenge_ext_nonzero::<E>()).collect();
    let rho_r8 = tr.challenge_ext::<E>();
    let rho_top1 = tr.challenge_ext::<E>();
    let rho_top2 = tr.challenge_ext::<E>();
    let rho_b = tr.challenge_ext::<E>();

    let mut sum_gamma_c = E::ZERO;
    for s in 0..BITGKR_NUM_STREAMS {
        sum_gamma_c += gamma_s[s] * claims_c[s];
    }

    let bsw = compute_bit_stream_weights(sched, &r_eval, &k_eval, &gamma_s);
    let eq_tau_d = build_eq_table_pub(&tau_d);

    // Assemble `d_fp[0..n_d]` from `poly_w` (real `D` slots + 128 fresh random 3-bit blinding limbs!)
    let mut d_fp = vec![Fp::ZERO; n_d];
    let real_d_priv = sched.build_real_d_priv_slots();
    for (j, &ps) in real_d_priv.iter().enumerate() {
        d_fp[j] = poly_w[layout.slot_to_poly_idx(ps as usize)];
    }
    for i in 0..BITGKR_D_BLIND_LEN {
        d_fp[d_blind_start + i] =
            poly_w[layout.slot_to_poly_idx(layout.bitgkr_d_blind_start + i)];
    }

    // Build `l_b1[0..n_d]` and `l_b2[0..n_d]` (and check exact linear consistency in debug!)
    let mut l_b1 = vec![E::ZERO; n_d];
    let mut l_b2 = vec![E::ZERO; n_d];
    let two_fp = Fp::TWO;
    let four_fp = Fp::new(4);
    for (w, wt) in bsw.wt512.iter().enumerate() {
        let base_d = w * 22;
        for l in 0..22usize {
            let b0_idx = 3 * l;
            let mut c0 = E::ZERO;
            let mut c1 = E::ZERO;
            let mut c2 = E::ZERO;
            for p in 0..5 {
                let wp = wt[p];
                if wp != E::ZERO {
                    c0 += wp * bsw.bw512[p][b0_idx];
                    if b0_idx + 1 < 64 {
                        c1 += wp * bsw.bw512[p][b0_idx + 1];
                        c2 += wp * bsw.bw512[p][b0_idx + 2];
                    }
                }
            }
            let d_idx = base_d + l;
            let mut v1 = c1 - c0.scale_fp(two_fp);
            let mut v2 = c2 - c0.scale_fp(four_fp);
            if l == 21 {
                v1 += rho_top1 * eq_tau_d[d_idx];
                v2 += rho_top2 * eq_tau_d[d_idx];
            }
            l_b1[d_idx] = v1;
            l_b2[d_idx] = v2;
        }
    }
    let off256 = sched.off256();
    for (w, wt) in bsw.wt256.iter().enumerate() {
        let base_d = off256 + w * 11;
        for l in 0..11usize {
            let b0_idx = 3 * l;
            let mut c0 = E::ZERO;
            let mut c1 = E::ZERO;
            let mut c2 = E::ZERO;
            for p in 0..5 {
                let wp = wt[p];
                if wp != E::ZERO {
                    c0 += wp * bsw.bw256[p][b0_idx];
                    c1 += wp * bsw.bw256[p][b0_idx + 1];
                    if b0_idx + 2 < 32 {
                        c2 += wp * bsw.bw256[p][b0_idx + 2];
                    }
                }
            }
            let d_idx = base_d + l;
            l_b1[d_idx] = c1 - c0.scale_fp(two_fp);
            let mut v2 = c2 - c0.scale_fp(four_fp);
            if l == 10 {
                v2 += rho_top2 * eq_tau_d[d_idx];
            }
            l_b2[d_idx] = v2;
        }
    }

    // Compute exact masked sum `s_masked_b`
    let mut s_real_b = E::ZERO;
    for j in 0..n_d {
        let x = d_fp[j].0;
        debug_assert!(x < 8);
        if ((x >> 1) & 1) == 1 {
            s_real_b += l_b1[j];
        }
        if ((x >> 2) & 1) == 1 {
            s_real_b += l_b2[j];
        }
    }
    let s_mb = mask_scb.hypercube_sum();
    let s_masked_b = s_real_b + rho_b * s_mb;
    wire.push(s_masked_b);
    tr.absorb_ext(0x7A, s_masked_b);

    let mut eq_r8: Vec<E> = eq_tau_d.iter().map(|&e| rho_r8 * e).collect();
    let mut r_d: Vec<E> = Vec::with_capacity(scb_vars);
    let mut cur_sum_b = s_masked_b;
    let pts9 = [0u32, 2, 3, 4, 5, 6, 7, 8, 9];

    // Round 0 of Sumcheck B: base-field `d_fp`!
    let mut d_ext = {
        let half = n_d / 2;
        let (dfp_r, lb1_r, lb2_r, er8_r) = (&d_fp, &l_b1, &l_b2, &eq_r8);
        let mut g9 = thread::scope(|sc| {
            let chunk = (half + nt - 1) / nt;
            let handles: Vec<_> = (0..nt)
                .map(|tid| {
                    let lo = tid * chunk;
                    let hi = ((tid + 1) * chunk).min(half);
                    sc.spawn(move || {
                        let mut acc = [E::ZERO; 9];
                        for j in lo..hi {
                            let x0 = dfp_r[2 * j];
                            let xd = dfp_r[2 * j + 1] - x0;
                            let b1_0 = lb1_r[2 * j]; let b1_d = lb1_r[2 * j + 1] - b1_0;
                            let b2_0 = lb2_r[2 * j]; let b2_d = lb2_r[2 * j + 1] - b2_0;
                            let e0 = er8_r[2 * j];   let ed = er8_r[2 * j + 1] - e0;
                            // t = 0 (`range8(x0) == 0` since x0 ∈ 0..8!)
                            if ((x0.0 >> 1) & 1) == 1 { acc[0] += b1_0; }
                            if ((x0.0 >> 2) & 1) == 1 { acc[0] += b2_0; }
                            // t = 2..9
                            for pi in 1..9 {
                                let tf = Fp::new(pts9[pi]);
                                let xt = x0 + xd * tf;
                                let y1 = eval_b1_fp(xt);
                                let y2 = eval_b2_fp(xt);
                                let yr = eval_r8_fp(xt);
                                let l1t = b1_0 + b1_d.scale_fp(tf);
                                let l2t = b2_0 + b2_d.scale_fp(tf);
                                let et = e0 + ed.scale_fp(tf);
                                acc[pi] += l1t.scale_fp(y1) + l2t.scale_fp(y2) + et.scale_fp(yr);
                            }
                        }
                        acc
                    })
                })
                .collect();
            let mut tot = [E::ZERO; 9];
            for h in handles {
                let x = h.join().unwrap();
                for i in 0..9 { tot[i] += x[i]; }
            }
            tot
        });
        let rm0 = mask_scb.round_evals_0_2to9(0, &r_d);
        for i in 0..9 {
            g9[i] += rho_b * rm0[i];
        }
        let g1 = cur_sum_b - g9[0];
        for i in 0..9 {
            wire.push(g9[i]);
            tr.absorb_ext(0x80 + (i as u8), g9[i]);
        }
        if sc9_t > 1 {
            tr.sks_stretch(sc9_t, 1);
        }
        let rd0 = tr.challenge_ext::<E>();
        r_d.push(rd0);
        let full10 = [g9[0], g1, g9[1], g9[2], g9[3], g9[4], g9[5], g9[6], g9[7], g9[8]];
        cur_sum_b = eval_deg_n_pub(&full10, rd0);
        l_b1 = fold_ext_vec_pub(&l_b1, rd0);
        l_b2 = fold_ext_vec_pub(&l_b2, rd0);
        eq_r8 = fold_ext_vec_pub(&eq_r8, rd0);
        fold_fp_to_ext_vec_pub(&d_fp, rd0)
    };
    drop(d_fp);

    // Rounds `1..scb_vars` of Sumcheck B (extension field `E`)!
    for round_k in 1..scb_vars {
        let half = d_ext.len() / 2;
        let (de_r, lb1_r, lb2_r, er8_r) = (&d_ext, &l_b1, &l_b2, &eq_r8);
        let mut g9 = if half >= 1024 {
            thread::scope(|sc| {
                let chunk = (half + nt - 1) / nt;
                let handles: Vec<_> = (0..nt)
                    .map(|tid| {
                        let lo = tid * chunk;
                        let hi = ((tid + 1) * chunk).min(half);
                        sc.spawn(move || {
                            let mut acc = [E::ZERO; 9];
                            for j in lo..hi {
                                let x0 = de_r[2 * j];  let xd = de_r[2 * j + 1] - x0;
                                let b1_0 = lb1_r[2 * j]; let b1_d = lb1_r[2 * j + 1] - b1_0;
                                let b2_0 = lb2_r[2 * j]; let b2_d = lb2_r[2 * j + 1] - b2_0;
                                let e0 = er8_r[2 * j];   let ed = er8_r[2 * j + 1] - e0;
                                for pi in 0..9 {
                                    let tf = Fp::new(pts9[pi]);
                                    let xt = if pi == 0 { x0 } else { x0 + xd.scale_fp(tf) };
                                    let l1t = if pi == 0 { b1_0 } else { b1_0 + b1_d.scale_fp(tf) };
                                    let l2t = if pi == 0 { b2_0 } else { b2_0 + b2_d.scale_fp(tf) };
                                    let et = if pi == 0 { e0 } else { e0 + ed.scale_fp(tf) };
                                    acc[pi] += l1t * eval_b1_ext(xt)
                                        + l2t * eval_b2_ext(xt)
                                        + et * eval_r8_ext(xt);
                                }
                            }
                            acc
                        })
                    })
                    .collect();
                let mut tot = [E::ZERO; 9];
                for h in handles {
                    let x = h.join().unwrap();
                    for i in 0..9 { tot[i] += x[i]; }
                }
                tot
            })
        } else {
            let mut acc = [E::ZERO; 9];
            for j in 0..half {
                let x0 = de_r[2 * j];  let xd = de_r[2 * j + 1] - x0;
                let b1_0 = lb1_r[2 * j]; let b1_d = lb1_r[2 * j + 1] - b1_0;
                let b2_0 = lb2_r[2 * j]; let b2_d = lb2_r[2 * j + 1] - b2_0;
                let e0 = er8_r[2 * j];   let ed = er8_r[2 * j + 1] - e0;
                for pi in 0..9 {
                    let tf = Fp::new(pts9[pi]);
                    let xt = if pi == 0 { x0 } else { x0 + xd.scale_fp(tf) };
                    let l1t = if pi == 0 { b1_0 } else { b1_0 + b1_d.scale_fp(tf) };
                    let l2t = if pi == 0 { b2_0 } else { b2_0 + b2_d.scale_fp(tf) };
                    let et = if pi == 0 { e0 } else { e0 + ed.scale_fp(tf) };
                    acc[pi] += l1t * eval_b1_ext(xt)
                        + l2t * eval_b2_ext(xt)
                        + et * eval_r8_ext(xt);
                }
            }
            acc
        };
        let rm = mask_scb.round_evals_0_2to9(round_k, &r_d);
        for i in 0..9 {
            g9[i] += rho_b * rm[i];
        }
        let g1 = cur_sum_b - g9[0];
        for i in 0..9 {
            wire.push(g9[i]);
            tr.absorb_ext(0x80 + (i as u8), g9[i]);
        }
        if sc9_t > 1 {
            tr.sks_stretch(sc9_t, 1);
        }
        let rdk = tr.challenge_ext::<E>();
        r_d.push(rdk);
        let full10 = [g9[0], g1, g9[1], g9[2], g9[3], g9[4], g9[5], g9[6], g9[7], g9[8]];
        cur_sum_b = eval_deg_n_pub(&full10, rdk);
        d_ext = fold_ext_vec_pub(&d_ext, rdk);
        l_b1 = fold_ext_vec_pub(&l_b1, rdk);
        l_b2 = fold_ext_vec_pub(&l_b2, rdk);
        eq_r8 = fold_ext_vec_pub(&eq_r8, rdk);
    }

    let v_d = d_ext[0];
    let v_mb = mask_scb.eval_at(&r_d);
    #[cfg(debug_assertions)]
    {
        let chk = l_b1[0] * eval_b1_ext(v_d)
            + l_b2[0] * eval_b2_ext(v_d)
            + eq_r8[0] * eval_r8_ext(v_d)
            + rho_b * v_mb;
        assert_eq!(chk, cur_sum_b, "Bit-GKR Sumcheck B final check failed!");
    }
    wire.push(v_d);
    wire.push(v_mb);
    tr.absorb_ext(0x8A, v_d);
    tr.absorb_ext(0x8B, v_mb);
    debug_assert_eq!(wire.len(), sched.wire_ext_len());

    BitGkrProveOut {
        wire_elems: wire,
        tau_r,
        alpha_e,
        alpha_a,
        alpha_w,
        rho_a,
        s_masked_a,
        r_eval,
        k_eval,
        v_ma,
        bsw,
        sum_gamma_c,
        rho_b,
        s_masked_b,
        r_d,
        v_d,
        v_mb,
    }
}

/// Accumulate ALL Bit-GKR linear terms (`M_rhs`, `M_blind`, `L_x`, `D(r_d)`, `mask_sca`, `mask_scb`)
/// into `m_priv: &mut [E]` and return `(target_bitgkr: E)` for the prover!
pub fn fold_bitgkr_linear_into_dense<E: ExtField>(
    sched: &ShaBitGkrSchedule,
    layout: &ZkPolyLayout,
    out: &BitGkrProveOut<E>,
    lam_rhs: E,
    lam_stream: E,
    lam_d: E,
    lam_ma_eval: E,
    lam_mb_eval: E,
    m_priv: &mut [E],
) -> E {
    // 1. `lam_rhs * (M_rhs + rho_a * S(mask_sca) == s_masked_a - pub_rhs)`
    let pub_rhs = accumulate_bitgkr_rhs_dense(
        sched, layout, &out.tau_r, &out.alpha_e, &out.alpha_a, &out.alpha_w, lam_rhs, m_priv,
    );
    // 2. `lam_stream * (M_blind + L_x - rho_b * S(mask_scb) == sum_gamma_c - pub_const - s_masked_b)`
    for (t, &(u_priv, _, _)) in sched.blind_rows.iter().enumerate() {
        let bw = lam_stream * out.bsw.blind_row_w[t];
        for s in 0..BITGKR_NUM_STREAMS {
            m_priv[layout.slot_to_poly_idx(u_priv[s] as usize)] += bw * out.bsw.gamma_s[s];
        }
    }
    for (w, wt) in out.bsw.wt512.iter().enumerate() {
        let s_priv = sched.words512_priv_start[w] as usize;
        for l in 0..22usize {
            let b0 = 3 * l;
            let mut c0 = E::ZERO;
            for p in 0..5 {
                if wt[p] != E::ZERO {
                    c0 += wt[p] * out.bsw.bw512[p][b0];
                }
            }
            if c0 != E::ZERO {
                m_priv[layout.slot_to_poly_idx(s_priv + l)] += lam_stream * c0;
            }
        }
    }
    for (w, wt) in out.bsw.wt256.iter().enumerate() {
        let s_priv = sched.words256_priv_start[w] as usize;
        for l in 0..11usize {
            let b0 = 3 * l;
            let mut c0 = E::ZERO;
            for p in 0..5 {
                if wt[p] != E::ZERO {
                    c0 += wt[p] * out.bsw.bw256[p][b0];
                }
            }
            if c0 != E::ZERO {
                m_priv[layout.slot_to_poly_idx(s_priv + l)] += lam_stream * c0;
            }
        }
    }
    // 3. `lam_d * (D(r_d) == v_d)`
    let eq_d = build_eq_table_pub(&out.r_d);
    let real_d_priv = sched.build_real_d_priv_slots();
    for (j, &ps) in real_d_priv.iter().enumerate() {
        m_priv[layout.slot_to_poly_idx(ps as usize)] += lam_d * eq_d[j];
    }
    let d_blind_start = sched.d_blind_start();
    for i in 0..BITGKR_D_BLIND_LEN {
        let j = d_blind_start + i;
        m_priv[layout.slot_to_poly_idx(layout.bitgkr_d_blind_start + i)] += lam_d * eq_d[j];
    }
    // 4. CFS17 masks `mask_sca` (`lam_rhs * rho_a * S + lam_ma_eval * eval`) and `mask_scb` (`-lam_stream * rho_b * S + lam_mb_eval * eval`)
    for (p_idx, coeff) in sca_mask_linear_terms(
        layout, layout.sca_mask_start, &out.tau_r, &out.r_eval, &out.k_eval, lam_rhs * out.rho_a, lam_ma_eval,
    ) {
        m_priv[p_idx] += coeff;
    }
    for (p_idx, coeff) in scb_mask_linear_terms(
        layout, layout.scb_mask_start, &out.r_d, -(lam_stream * out.rho_b), lam_mb_eval,
    ) {
        m_priv[p_idx] += coeff;
    }

    lam_rhs * (out.s_masked_a - pub_rhs)
        + lam_stream * (out.sum_gamma_c - out.bsw.pub_const - out.s_masked_b)
        + lam_d * out.v_d
        + lam_ma_eval * out.v_ma
        + lam_mb_eval * out.v_mb
}

/// Verified Bit-GKR transcript state returned by `verify_sha_bitgkr` for WHIR Round-0 evaluation!
pub struct BitGkrVerifyOut<E: ExtField> {
    pub tau_r: Vec<E>,
    pub alpha_e: [E; 3],
    pub alpha_a: [E; 3],
    pub alpha_w: [E; 3],
    pub rho_a: E,
    pub s_masked_a: E,
    pub r_eval: Vec<E>,
    pub k_eval: Vec<E>,
    pub v_ma: E,
    pub bsw: BitStreamWeights<E>,
    pub sum_gamma_c: E,
    pub rho_b: E,
    pub s_masked_b: E,
    pub r_d: Vec<E>,
    pub eq_d: Vec<E>,
    pub v_d: E,
    pub v_mb: E,
    pub pub_rhs: E,
}

/// Independent Verifier for 3-Bit SHA Bit-GKR (`Sumcheck A` + `Sumcheck B`, `< 1 ms` in Rust!).
pub fn verify_sha_bitgkr<E: ExtField>(
    sched: &ShaBitGkrSchedule,
    wire: &[E],
    sc9_t: u64,
    sc5_t: u64,
    sc2_gkr_t: u64,
    tr: &mut Transcript,
) -> Result<BitGkrVerifyOut<E>, &'static str> {
    let log_r = sched.log_r();
    let scb_vars = sched.scb_vars();
    if wire.len() != sched.wire_ext_len() {
        return Err("bitgkr: invalid wire length");
    }
    let mut idx = 0usize;

    // 1. Verify Sumcheck A
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let tau_r: Vec<E> = (0..log_r).map(|_| tr.challenge_ext_nonzero::<E>()).collect();
    let alpha_e: [E; 3] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let alpha_a: [E; 3] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let alpha_w: [E; 3] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let rho_a = tr.challenge_ext::<E>();

    let s_masked_a = wire[idx]; idx += 1;
    tr.absorb_ext(0x70, s_masked_a);

    let mut cur_sum_a = s_masked_a;
    let mut r_eval = Vec::with_capacity(log_r);
    for round_i in 0..log_r {
        let h0 = wire[idx]; let h2 = wire[idx + 1]; let h3 = wire[idx + 2];
        idx += 3;
        let h1 = (cur_sum_a - (E::ONE - tau_r[round_i]) * h0) * tau_r[round_i].inv();
        tr.absorb_ext(0x71, h0);
        tr.absorb_ext(0x72, h2);
        tr.absorb_ext(0x73, h3);
        if sc5_t > 1 {
            tr.sks_stretch(sc5_t, 1);
        }
        let ri = tr.challenge_ext::<E>();
        r_eval.push(ri);
        cur_sum_a = eval_deg_n_pub(&[h0, h1, h2, h3], ri);
    }

    let mut k_eval = Vec::with_capacity(BITGKR_LOG_K);
    for _ in 0..BITGKR_LOG_K {
        let g0 = wire[idx]; let g2 = wire[idx + 1]; let g3 = wire[idx + 2]; let g4 = wire[idx + 3];
        idx += 4;
        let g1 = cur_sum_a - g0;
        tr.absorb_ext(0x74, g0);
        tr.absorb_ext(0x75, g2);
        tr.absorb_ext(0x76, g3);
        tr.absorb_ext(0x77, g4);
        if sc5_t > 1 {
            tr.sks_stretch(sc5_t, 1);
        }
        let kj = tr.challenge_ext::<E>();
        k_eval.push(kj);
        cur_sum_a = eval_deg_n_pub(&[g0, g1, g2, g3, g4], kj);
    }

    let mut claims_c = [E::ZERO; BITGKR_NUM_STREAMS];
    for s in 0..BITGKR_NUM_STREAMS {
        claims_c[s] = wire[idx]; idx += 1;
        tr.absorb_ext(0x78, claims_c[s]);
    }
    let v_ma = wire[idx]; idx += 1;
    tr.absorb_ext(0x79, v_ma);

    // Check Sumcheck A final gate evaluation
    let (w_t1, w_a, w_w) = build_bit_weights(&alpha_e, &alpha_a, &alpha_w);
    let eq_k = build_eq_table_pub(&k_eval);
    let mut wt1_e = E::ZERO;
    let mut wa_e = E::ZERO;
    let mut ww_e = E::ZERO;
    for k in 0..BITGKR_N_BITS {
        let ek = eq_k[k];
        wt1_e += w_t1[k] * ek;
        wa_e += w_a[k] * ek;
        ww_e += w_w[k] * ek;
    }
    let gt1 = gate_xor3_ext(claims_c[0], claims_c[1], claims_c[2])
        + gate_ch_ext(claims_c[3], claims_c[4], claims_c[5]);
    let ga = gate_xor3_ext(claims_c[6], claims_c[7], claims_c[8])
        + gate_maj_ext(claims_c[9], claims_c[10], claims_c[11]);
    let gw = gate_xor3_ext(claims_c[12], claims_c[13], claims_c[14])
        + gate_xor3_ext(claims_c[15], claims_c[16], claims_c[17]);
    if wt1_e * gt1 + wa_e * ga + ww_e * gw + rho_a * v_ma != cur_sum_a {
        return Err("bitgkr: Sumcheck A final gate evaluation mismatch");
    }

    // 2. Verify Sumcheck B
    if sc2_gkr_t > 1 {
        tr.sks_stretch(sc2_gkr_t, 1);
    }
    let gamma_s: [E; BITGKR_NUM_STREAMS] = std::array::from_fn(|_| tr.challenge_ext::<E>());
    let tau_d: Vec<E> = (0..scb_vars).map(|_| tr.challenge_ext_nonzero::<E>()).collect();
    let rho_r8 = tr.challenge_ext::<E>();
    let rho_top1 = tr.challenge_ext::<E>();
    let rho_top2 = tr.challenge_ext::<E>();
    let rho_b = tr.challenge_ext::<E>();

    let mut sum_gamma_c = E::ZERO;
    for s in 0..BITGKR_NUM_STREAMS {
        sum_gamma_c += gamma_s[s] * claims_c[s];
    }

    let s_masked_b = wire[idx]; idx += 1;
    tr.absorb_ext(0x7A, s_masked_b);

    let mut cur_sum_b = s_masked_b;
    let mut r_d = Vec::with_capacity(scb_vars);
    for _ in 0..scb_vars {
        let mut g9 = [E::ZERO; 9];
        for i in 0..9 {
            g9[i] = wire[idx]; idx += 1;
            tr.absorb_ext(0x80 + (i as u8), g9[i]);
        }
        let g1 = cur_sum_b - g9[0];
        if sc9_t > 1 {
            tr.sks_stretch(sc9_t, 1);
        }
        let rdk = tr.challenge_ext::<E>();
        r_d.push(rdk);
        let full10 = [g9[0], g1, g9[1], g9[2], g9[3], g9[4], g9[5], g9[6], g9[7], g9[8]];
        cur_sum_b = eval_deg_n_pub(&full10, rdk);
    }
    let v_d = wire[idx]; idx += 1;
    let v_mb = wire[idx]; idx += 1;
    debug_assert_eq!(idx, wire.len());
    tr.absorb_ext(0x8A, v_d);
    tr.absorb_ext(0x8B, v_mb);

    // Evaluate `L_b1(r_d)`, `L_b2(r_d)`, and `eq(tau_d, r_d)` in `< 0.5 ms` (factored & 18-core parallel)!
    let bsw = compute_bit_stream_weights(sched, &r_eval, &k_eval, &gamma_s);
    let eq_d = build_eq_table_pub(&r_d);
    let eq_tau_d = build_eq_table_pub(&tau_d);

    let two_fp = Fp::TWO;
    let four_fp = Fp::new(4);
    let nt = num_threads();
    let n_w512 = bsw.wt512.len();
    let (s512, top512) = if n_w512 >= 256 {
        let w_chunk = (n_w512 + nt - 1) / nt;
        let wt_ref = &bsw.wt512;
        let eq_d_ref = &eq_d;
        let eq_td_ref = &eq_tau_d;
        thread::scope(|sc| {
            let handles: Vec<_> = (0..nt)
                .map(|tid| {
                    let lo = tid * w_chunk;
                    let hi = ((tid + 1) * w_chunk).min(n_w512);
                    sc.spawn(move || {
                        let mut loc_s = [[E::ZERO; 22]; 5];
                        let mut loc_top = E::ZERO;
                        for w in lo..hi {
                            let wt = &wt_ref[w];
                            let base_d = w * 22;
                            for p in 0..5 {
                                let wp = wt[p];
                                if wp != E::ZERO {
                                    for l in 0..22usize {
                                        loc_s[p][l] += wp * eq_d_ref[base_d + l];
                                    }
                                }
                            }
                            let top_idx = base_d + 21;
                            loc_top += eq_td_ref[top_idx] * eq_d_ref[top_idx];
                        }
                        (loc_s, loc_top)
                    })
                })
                .collect();
            let mut tot_s = [[E::ZERO; 22]; 5];
            let mut tot_top = E::ZERO;
            for h in handles {
                let (ls, lt) = h.join().unwrap();
                for p in 0..5 {
                    for l in 0..22 {
                        tot_s[p][l] += ls[p][l];
                    }
                }
                tot_top += lt;
            }
            (tot_s, tot_top)
        })
    } else {
        let mut tot_s = [[E::ZERO; 22]; 5];
        let mut tot_top = E::ZERO;
        for (w, wt) in bsw.wt512.iter().enumerate() {
            let base_d = w * 22;
            for p in 0..5 {
                let wp = wt[p];
                if wp != E::ZERO {
                    for l in 0..22usize {
                        tot_s[p][l] += wp * eq_d[base_d + l];
                    }
                }
            }
            let top_idx = base_d + 21;
            tot_top += eq_tau_d[top_idx] * eq_d[top_idx];
        }
        (tot_s, tot_top)
    };

    let mut lb1_eval = rho_top1 * top512;
    let mut lb2_eval = rho_top2 * top512;
    for p in 0..5 {
        for l in 0..22usize {
            let sp = s512[p][l];
            if sp == E::ZERO {
                continue;
            }
            let b0 = 3 * l;
            let c0 = bsw.bw512[p][b0];
            let (c1, c2) = if b0 + 1 < 64 {
                (bsw.bw512[p][b0 + 1], bsw.bw512[p][b0 + 2])
            } else {
                (E::ZERO, E::ZERO)
            };
            lb1_eval += sp * (c1 - c0.scale_fp(two_fp));
            lb2_eval += sp * (c2 - c0.scale_fp(four_fp));
        }
    }

    let off256 = sched.off256();
    let mut s256 = [[E::ZERO; 11]; 5];
    let mut top256 = E::ZERO;
    for (w, wt) in bsw.wt256.iter().enumerate() {
        let base_d = off256 + w * 11;
        for p in 0..5 {
            let wp = wt[p];
            if wp != E::ZERO {
                for l in 0..11usize {
                    s256[p][l] += wp * eq_d[base_d + l];
                }
            }
        }
        let top_idx = base_d + 10;
        top256 += eq_tau_d[top_idx] * eq_d[top_idx];
    }
    lb2_eval += rho_top2 * top256;
    for p in 0..5 {
        for l in 0..11usize {
            let sp = s256[p][l];
            if sp == E::ZERO {
                continue;
            }
            let b0 = 3 * l;
            let c0 = bsw.bw256[p][b0];
            let c1 = bsw.bw256[p][b0 + 1];
            let c2 = if b0 + 2 < 32 { bsw.bw256[p][b0 + 2] } else { E::ZERO };
            lb1_eval += sp * (c1 - c0.scale_fp(two_fp));
            lb2_eval += sp * (c2 - c0.scale_fp(four_fp));
        }
    }

    let mut eq_tau_rd = E::ONE;
    for i in 0..scb_vars {
        eq_tau_rd *= (E::ONE - tau_d[i]) * (E::ONE - r_d[i]) + tau_d[i] * r_d[i];
    }
    let chk_b = lb1_eval * eval_b1_ext(v_d)
        + lb2_eval * eval_b2_ext(v_d)
        + (rho_r8 * eq_tau_rd) * eval_r8_ext(v_d)
        + rho_b * v_mb;
    if chk_b != cur_sum_b {
        return Err("bitgkr: Sumcheck B final evaluation mismatch");
    }

    // Compute public constant sum `pub_rhs` of `M_rhs`
    let eq_r_tau = build_eq_table_pub(&tau_r);
    let mut pub_rhs = E::ZERO;
    for (r, row) in sched.rows.iter().enumerate() {
        let er = eq_r_tau[r];
        let n_l = if row.is_256 { 2 } else { 3 };
        for (eq, alphas) in [(&row.eq_e, &alpha_e), (&row.eq_a, &alpha_a), (&row.eq_w, &alpha_w)] {
            if !eq.active {
                continue;
            }
            for l in 0..n_l {
                if eq.const_sub[l] != 0 {
                    pub_rhs -= (er * alphas[l]).scale_fp(Fp::new(eq.const_sub[l]));
                }
            }
        }
    }

    Ok(BitGkrVerifyOut {
        tau_r,
        alpha_e,
        alpha_a,
        alpha_w,
        rho_a,
        s_masked_a,
        r_eval,
        k_eval,
        v_ma,
        bsw,
        sum_gamma_c,
        rho_b,
        s_masked_b,
        r_d,
        eq_d,
        v_d,
        v_mb,
        pub_rhs,
    })
}

/// Pre-multiply a `G -> P` lift basis `u_basis` by a fixed scalar `s ∈ G`:
/// `out[b] = apply_lift_basis(s * e_b, u_basis)`, so `apply_lift_basis(x, &out) == apply_lift_basis(s * x, u_basis)`!
fn scale_lift_basis<G: ExtField, P: ExtField>(s: G, u_basis: &[P]) -> Vec<P> {
    let mut out = Vec::with_capacity(G::DEG);
    for b in 0..G::DEG {
        let mut c = [Fp::ZERO; 7];
        c[b] = Fp::ONE;
        let eb = G::from_coeffs(&c[..G::DEG]);
        out.push(apply_lift_basis(s * eb, u_basis));
    }
    out
}

/// Independent Verifier **18-Core ZERO-ALLOCATION** folded evaluation of ALL Bit-GKR linear terms against
/// `eq_lo[lo] * final_coeffs[hi]` via precomputed lift basis `u_basis` (works identically for same-field & mixed-field!)!
pub fn eval_bitgkr_linear_at_folded<G: ExtField, P: ExtField>(
    sched: &ShaBitGkrSchedule,
    layout: &ZkPolyLayout,
    vout: &BitGkrVerifyOut<G>,
    lam_rhs: G,
    lam_stream: G,
    lam_d: G,
    lam_ma_eval: G,
    lam_mb_eval: G,
    eq_lo: &[P],
    final_coeffs: &[P],
    folded_vars: usize,
    u_basis: &[P],
) -> P {
    let lo_mask = (1usize << folded_vars) - 1;
    let nt = num_threads();
    let u_rhs = scale_lift_basis(lam_rhs, u_basis);
    let u_stream = scale_lift_basis(lam_stream, u_basis);
    let u_d = scale_lift_basis(lam_d, u_basis);
    let eq_r = build_eq_table_pub(&vout.tau_r);
    let real_d_priv = sched.build_real_d_priv_slots();

    let n_rows = sched.rows.len();
    let n_w512 = vout.bsw.wt512.len();
    let n_d = real_d_priv.len();
    let r_chunk = (n_rows + nt - 1) / nt;
    let w_chunk = (n_w512 + nt - 1) / nt;
    let d_chunk = (n_d + nt - 1) / nt;

    let mut acc = thread::scope(|sc| {
        let eq_r_ref = &eq_r;
        let u_rhs_ref = &u_rhs;
        let u_stream_ref = &u_stream;
        let u_d_ref = &u_d;
        let real_d_ref = &real_d_priv;
        let handles: Vec<_> = (0..nt)
            .map(|tid| {
                let r_lo = tid * r_chunk;
                let r_hi = ((tid + 1) * r_chunk).min(n_rows);
                let w_lo = tid * w_chunk;
                let w_hi = ((tid + 1) * w_chunk).min(n_w512);
                let d_lo = tid * d_chunk;
                let d_hi = ((tid + 1) * d_chunk).min(n_d);
                sc.spawn(move || {
                    let w_slot = |p_idx: usize| -> P {
                        eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars]
                    };
                    let mut loc = P::ZERO;

                    // 1. `M_rhs` slice
                    let mut eval_eq = |eq: &RhsAddEq, is_256: bool, alphas: &[G; 3], er: G| {
                        if !eq.active {
                            return;
                        }
                        let n_l = if is_256 { 2 } else { 3 };
                        let wp: [P; 3] = [
                            apply_lift_basis(er * alphas[0], u_rhs_ref),
                            apply_lift_basis(er * alphas[1], u_rhs_ref),
                            if n_l == 3 { apply_lift_basis(er * alphas[2], u_rhs_ref) } else { P::ZERO },
                        ];
                        for op in &eq.ops {
                            match *op {
                                RhsWordOp::Limbs3_64 { priv_slot, sign } => {
                                    let s = priv_slot as usize;
                                    let mut s0 = P::ZERO;
                                    let mut s1 = P::ZERO;
                                    for j in 0..8 {
                                        let p8 = Fp::new(1u32 << (3 * j));
                                        s0 += w_slot(layout.slot_to_poly_idx(s + j)).scale_fp(p8);
                                        s1 += w_slot(layout.slot_to_poly_idx(s + 8 + j)).scale_fp(p8);
                                    }
                                    let mut s2 = P::ZERO;
                                    for j in 0..5 {
                                        s2 += w_slot(layout.slot_to_poly_idx(s + 16 + j))
                                            .scale_fp(Fp::new(1u32 << (3 * j)));
                                    }
                                    s2 += w_slot(layout.slot_to_poly_idx(s + 21)).scale_fp(Fp::new(1u32 << 15));
                                    let term = wp[0] * s0 + wp[1] * s1 + wp[2] * s2;
                                    if sign >= 0 { loc += term; } else { loc -= term; }
                                }
                                RhsWordOp::Bytes64 { priv_slots, sign } => {
                                    let s0 = w_slot(layout.slot_to_poly_idx(priv_slots[0] as usize))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[1] as usize)).scale_fp(Fp::new(256))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[2] as usize)).scale_fp(Fp::new(65536));
                                    let s1 = w_slot(layout.slot_to_poly_idx(priv_slots[3] as usize))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[4] as usize)).scale_fp(Fp::new(256))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[5] as usize)).scale_fp(Fp::new(65536));
                                    let s2 = w_slot(layout.slot_to_poly_idx(priv_slots[6] as usize))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[7] as usize)).scale_fp(Fp::new(256));
                                    let term = wp[0] * s0 + wp[1] * s1 + wp[2] * s2;
                                    if sign >= 0 { loc += term; } else { loc -= term; }
                                }
                                RhsWordOp::Limbs3_32 { priv_slot, sign } => {
                                    let s = priv_slot as usize;
                                    let mut s0 = P::ZERO;
                                    for j in 0..8 {
                                        s0 += w_slot(layout.slot_to_poly_idx(s + j)).scale_fp(Fp::new(1u32 << (3 * j)));
                                    }
                                    let s1 = w_slot(layout.slot_to_poly_idx(s + 8))
                                        + w_slot(layout.slot_to_poly_idx(s + 9)).scale_fp(Fp::new(8))
                                        + w_slot(layout.slot_to_poly_idx(s + 10)).scale_fp(Fp::new(64));
                                    let term = wp[0] * s0 + wp[1] * s1;
                                    if sign >= 0 { loc += term; } else { loc -= term; }
                                }
                                RhsWordOp::Bytes32 { priv_slots, sign } => {
                                    let s0 = w_slot(layout.slot_to_poly_idx(priv_slots[0] as usize))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[1] as usize)).scale_fp(Fp::new(256))
                                        + w_slot(layout.slot_to_poly_idx(priv_slots[2] as usize)).scale_fp(Fp::new(65536));
                                    let s1 = w_slot(layout.slot_to_poly_idx(priv_slots[3] as usize));
                                    let term = wp[0] * s0 + wp[1] * s1;
                                    if sign >= 0 { loc += term; } else { loc -= term; }
                                }
                            }
                        }
                        let shifts: [u32; 3] = if is_256 { [1 << 24, 1 << 8, 0] } else { [1 << 24, 1 << 24, 1 << 16] };
                        for l in 0..n_l {
                            let p_idx = layout.slot_to_poly_idx(eq.carry_priv_slots[l] as usize);
                            loc += wp[l] * w_slot(p_idx).scale_fp(Fp::new(shifts[l]));
                            if l > 0 {
                                let p_prev = layout.slot_to_poly_idx(eq.carry_priv_slots[l - 1] as usize);
                                loc -= wp[l] * w_slot(p_prev);
                            }
                        }
                    };
                    for r in r_lo..r_hi {
                        let row = &sched.rows[r];
                        let er = eq_r_ref[r];
                        eval_eq(&row.eq_e, row.is_256, &vout.alpha_e, er);
                        eval_eq(&row.eq_a, row.is_256, &vout.alpha_a, er);
                        eval_eq(&row.eq_w, row.is_256, &vout.alpha_w, er);
                    }

                    // 2. `L_x` SHA-512 slice
                    for w in w_lo..w_hi {
                        let wt = &vout.bsw.wt512[w];
                        let s_priv = sched.words512_priv_start[w] as usize;
                        for l in 0..22usize {
                            let b0 = 3 * l;
                            let mut c0 = G::ZERO;
                            for p in 0..5 {
                                if wt[p] != G::ZERO {
                                    c0 += wt[p] * vout.bsw.bw512[p][b0];
                                }
                            }
                            if c0 != G::ZERO {
                                loc += apply_lift_basis(c0, u_stream_ref)
                                    * w_slot(layout.slot_to_poly_idx(s_priv + l));
                            }
                        }
                    }

                    // 3. `D(r_d)` slice
                    for j in d_lo..d_hi {
                        let ps = real_d_ref[j];
                        loc += apply_lift_basis(vout.eq_d[j], u_d_ref)
                            * w_slot(layout.slot_to_poly_idx(ps as usize));
                    }

                    loc
                })
            })
            .collect();
        let mut tot = P::ZERO;
        for h in handles {
            tot += h.join().unwrap();
        }
        tot
    });

    let w_slot = |p_idx: usize| -> P { eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars] };

    // Small tail items: 7 blind rows, 356 SHA-256 words, 128 D-blinds, `mask_sca` + `mask_scb`
    let blind_row_start = sched.blind_row_start();
    let wt1_0 = vout.alpha_e[0] + vout.alpha_a[0];
    let wa_0 = vout.alpha_a[0];
    let ww_0 = vout.alpha_w[0];
    for (t, &(_, outs, _)) in sched.blind_rows.iter().enumerate() {
        let er = eq_r[blind_row_start + t];
        acc += apply_lift_basis(er * wt1_0, &u_rhs) * w_slot(layout.slot_to_poly_idx(outs[0] as usize));
        acc += apply_lift_basis(er * wa_0, &u_rhs) * w_slot(layout.slot_to_poly_idx(outs[1] as usize));
        acc += apply_lift_basis(er * ww_0, &u_rhs) * w_slot(layout.slot_to_poly_idx(outs[2] as usize));
    }

    for (t, &(u_priv, _, _)) in sched.blind_rows.iter().enumerate() {
        let bw = vout.bsw.blind_row_w[t];
        for s in 0..BITGKR_NUM_STREAMS {
            acc += apply_lift_basis(bw * vout.bsw.gamma_s[s], &u_stream)
                * w_slot(layout.slot_to_poly_idx(u_priv[s] as usize));
        }
    }
    for (w, wt) in vout.bsw.wt256.iter().enumerate() {
        let s_priv = sched.words256_priv_start[w] as usize;
        for l in 0..11usize {
            let b0 = 3 * l;
            let mut c0 = G::ZERO;
            for p in 0..5 {
                if wt[p] != G::ZERO {
                    c0 += wt[p] * vout.bsw.bw256[p][b0];
                }
            }
            if c0 != G::ZERO {
                acc += apply_lift_basis(c0, &u_stream)
                    * w_slot(layout.slot_to_poly_idx(s_priv + l));
            }
        }
    }

    let d_blind_start = sched.d_blind_start();
    for i in 0..BITGKR_D_BLIND_LEN {
        let j = d_blind_start + i;
        acc += apply_lift_basis(vout.eq_d[j], &u_d)
            * w_slot(layout.slot_to_poly_idx(layout.bitgkr_d_blind_start + i));
    }

    for (p_idx, coeff) in sca_mask_linear_terms(
        layout,
        layout.sca_mask_start,
        &vout.tau_r,
        &vout.r_eval,
        &vout.k_eval,
        lam_rhs * vout.rho_a,
        lam_ma_eval,
    ) {
        acc += apply_lift_basis(coeff, u_basis) * w_slot(p_idx);
    }
    for (p_idx, coeff) in scb_mask_linear_terms(
        layout,
        layout.scb_mask_start,
        &vout.r_d,
        -(lam_stream * vout.rho_b),
        lam_mb_eval,
    ) {
        acc += apply_lift_basis(coeff, u_basis) * w_slot(p_idx);
    }

    acc
}
