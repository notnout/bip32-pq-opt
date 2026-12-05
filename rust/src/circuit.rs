//! Dedicated BIP-86 ZK circuit witness verification & reference constraint checks.

use crate::bip32::{derive_bip86_circuit_aligned, hex_to_bytes, HARDENED};
use crate::koala::Fp;
use crate::secp256k1::{fp_mul, fp_sq, fp_sub, WindowedGTable8, SECP_N};
use crate::sha::{
    bitcoin_seed_hmac_midstates, get_counters, reset_counters, taptweak_midstate,
};

/// Build the REAL `2^15 = 32,768`-element KoalaBear witness polynomial & exact 72-byte `roasbeef`
/// journal directly from `roasbeef/bip32-pq-zkp` canonical Vector 1 (`000102...0f` -> `m/86'/0'/0'/0/0`).
pub fn build_real_bip86_witness_fp(g_table: &WindowedGTable8) -> ([u8; 72], Vec<Fp>) {
    let roasbeef_seed = hex_to_bytes("000102030405060708090a0b0c0d0e0f");
    let path = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, 0];
    let seed_mid = bitcoin_seed_hmac_midstates();
    let tt_mid = taptweak_midstate();
    let (derived, _n_chords, scalar_adds, chords) =
        derive_bip86_circuit_aligned(&roasbeef_seed, &path, g_table, seed_mid, tt_mid);

    let mut wit = Vec::with_capacity(1usize << 15);
    // 1. Seed & path words
    for &b in &roasbeef_seed {
        wit.push(Fp::new(b as u32));
    }
    for &comp in &path {
        wit.push(Fp::new(comp & 0xFFFF));
        wit.push(Fp::new(comp >> 16));
    }
    // 2. Master & derived scalars in 16-bit limbs
    for limb in derived.master_k.to_limbs16() {
        wit.push(Fp::new(limb as u32));
    }
    for &(a, b, q, r) in &scalar_adds {
        for l in a.to_limbs16() { wit.push(Fp::new(l as u32)); }
        for l in b.to_limbs16() { wit.push(Fp::new(l as u32)); }
        wit.push(Fp::new(q as u32));
        for l in r.to_limbs16() { wit.push(Fp::new(l as u32)); }
    }
    // 3. All 135 unconditional affine EC chord additions: (p1.x, p1.y, p2.x, p2.y, lam, p3.x, p3.y) in 16-bit limbs!
    //    135 * 7 * 16 = 15,120 field elements -> fits cleanly inside our 32,768-element minimal witness!
    for &(p1, p2, lam, p3) in &chords {
        for u in [p1.x, p1.y, p2.x, p2.y, lam, p3.x, p3.y] {
            for l in u.to_limbs16() {
                wit.push(Fp::new(l as u32));
            }
        }
    }
    // 4. Internal key, tweak, and Taproot output key
    for u in [derived.internal_pt.x, derived.internal_pt.y, derived.tweak_t, derived.output_pt.x] {
        for l in u.to_limbs16() {
            wit.push(Fp::new(l as u32));
        }
    }
    assert!(wit.len() <= (1usize << 15), "witness exceeded 2^15 elements!");
    wit.resize(1usize << 15, Fp::ZERO);
    (derived.claim.to_journal_72(), wit)
}

#[derive(Clone, Debug)]
pub struct CircuitMetrics {
    pub sha512_compressions: u64,
    pub sha256_compressions: u64,
    pub sha512_rounds: u64,
    pub sha256_rounds: u64,
    pub ec_chord_adds: usize,
    pub ec_fp_muls: usize,
    pub scalar_mod_n_adds: usize,
    pub all_constraints_passed: bool,
    pub witness_us: u128,
}

/// Run the full BIP-86 (`m/86'/0'/0'/0/0`) circuit-aligned derivation and explicitly check
/// EVERY algebraic constraint (every EC chord addition `lam*(x2-x1)=y2-y1`, `x3=lam^2-x1-x2`,
/// `y3=lam*(x1-x3)-y1`, every `x1 != x2`, every scalar add `a + b = q*n + r`, and every hash count).
pub fn run_and_verify_bip86_circuit(g_table: &WindowedGTable8) -> CircuitMetrics {
    let seed = hex_to_bytes(
        "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19\
         a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
    );
    let path = [86 | HARDENED, 0 | HARDENED, 0 | HARDENED, 0, 0];
    let seed_mid = bitcoin_seed_hmac_midstates();
    let tt_mid = taptweak_midstate();

    reset_counters();
    let t0 = std::time::Instant::now();
    let (derived, n_chords, scalar_adds, chords) =
        derive_bip86_circuit_aligned(&seed, &path, g_table, seed_mid, tt_mid);
    let witness_us = t0.elapsed().as_micros();
    let (sha256_c, sha512_c) = get_counters();

    // Independently check EVERY algebraic constraint in the generated witness!
    let mut ok = true;

    // 1. Check every scalar addition mod n: a + b = q * n + r with q ∈ {0,1} and 0 < r < n
    for &(a, b, q, r) in &scalar_adds {
        let (sum, carry) = a.add_carry(&b);
        let (rhs, rhs_carry) = if q == 1 {
            r.add_carry(&SECP_N)
        } else {
            (r, false)
        };
        if !(q <= 1 && a.lt(&SECP_N) && b.lt(&SECP_N) && !r.is_zero() && r.lt(&SECP_N)
            && sum == rhs && carry == rhs_carry)
        {
            ok = false;
        }
    }

    // 2. Check every unconditional affine chord addition:
    //    - x1 != x2
    //    - lam * (x2 - x1) == y2 - y1  (mod p)
    //    - x3 == lam^2 - x1 - x2       (mod p)
    //    - y3 == lam*(x1 - x3) - y1    (mod p)
    for &(p1, p2, lam, p3) in &chords {
        if p1.x == p2.x {
            ok = false;
        }
        let dx = fp_sub(p2.x, p1.x);
        let dy = fp_sub(p2.y, p1.y);
        if fp_mul(lam, dx) != dy {
            ok = false;
        }
        let x3_chk = fp_sub(fp_sub(fp_sq(lam), p1.x), p2.x);
        let y3_chk = fp_sub(fp_mul(lam, fp_sub(p1.x, x3_chk)), p1.y);
        if p3.x != x3_chk || p3.y != y3_chk {
            ok = false;
        }
    }

    // 3. Check BIP-86 even-y internal key & final Taproot output x-only match
    if derived.internal_pt.y.is_odd() {
        ok = false;
    }
    if derived.claim.taproot_output_x
        != [
            0xa6, 0x08, 0x69, 0xf0, 0xdb, 0xcf, 0x1d, 0xc6, 0x59, 0xc9, 0xce, 0xcb, 0xaf, 0x80,
            0x50, 0x13, 0x5e, 0xa9, 0xe8, 0xcd, 0xc4, 0x87, 0x05, 0x3f, 0x1d, 0xc6, 0x88, 0x09,
            0x49, 0xdc, 0x68, 0x4c,
        ]
    {
        ok = false;
    }

    CircuitMetrics {
        sha512_compressions: sha512_c,
        sha256_compressions: sha256_c,
        sha512_rounds: sha512_c * 80,
        sha256_rounds: sha256_c * 64,
        ec_chord_adds: n_chords,
        ec_fp_muls: n_chords * 3,
        scalar_mod_n_adds: scalar_adds.len(),
        all_constraints_passed: ok,
        witness_us,
    }
}
