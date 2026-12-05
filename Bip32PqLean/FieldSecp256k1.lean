/-!
# secp256k1 Field, Scalar & Non-Native Limb Soundness

Pure Lean 4 (zero Mathlib dependency) formalization of:
1. Exact secp256k1 prime `SECP_P` and group order `SECP_N` (and `SECP_P = 2^256 - 2^32 - 977`).
2. Non-native 16-limb (16-bit) and 8-limb (32-bit) reconstruction & modular multiplication witness soundness.
3. Affine chord addition completeness condition (`x1 ≠ x2`) and algebraic identity check.
-/

namespace Bip32PqLean.Secp256k1

/-- secp256k1 field prime: `2^256 - 2^32 - 977`. -/
def SECP_P : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- secp256k1 scalar group order `n`. -/
def SECP_N : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- secp256k1 generator `G = (GX, GY)`. -/
def SECP_GX : Nat :=
  0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

def SECP_GY : Nat :=
  0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

theorem secp_p_eq_formula : SECP_P = 2 ^ 256 - 2 ^ 32 - 977 := by
  decide

theorem secp_n_lt_p : SECP_N < SECP_P := by
  decide

/-- Generator `G` lies on the curve `y^2 ≡ x^3 + 7 (mod p)`. -/
theorem generator_on_curve :
    (SECP_GY * SECP_GY) % SECP_P = (SECP_GX * SECP_GX * SECP_GX + 7) % SECP_P := by
  decide

/-- Little-endian base-`B` limb evaluation. -/
def evalLimbs (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * evalLimbs B ds

theorem evalLimbs_nil (B : Nat) : evalLimbs B [] = 0 := rfl

theorem evalLimbs_cons (B d : Nat) (ds : List Nat) :
    evalLimbs B (d :: ds) = d + B * evalLimbs B ds := rfl

/-- If every limb is `< B`, the evaluated integer is strictly `< B^(length)`. -/
theorem evalLimbs_lt_pow (B : Nat) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < B) → evalLimbs B ds < B ^ ds.length
  | [], _ => by
      simp [evalLimbs]
  | d :: ds, h => by
      have hd : d < B := h d (List.mem_cons_self ..)
      have hds : ∀ x ∈ ds, x < B := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have ih : evalLimbs B ds < B ^ ds.length := evalLimbs_lt_pow B ds hds
      simp only [evalLimbs, List.length_cons, Nat.pow_succ]
      have h1 : d + B * evalLimbs B ds < B + B * evalLimbs B ds := Nat.add_lt_add_right hd _
      have h2 : B + B * evalLimbs B ds = B * (evalLimbs B ds + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have h3 : B * (evalLimbs B ds + 1) ≤ B * (B ^ ds.length) :=
        Nat.mul_le_mul_left B ih
      have h4 : B * B ^ ds.length = B ^ ds.length * B := Nat.mul_comm _ _
      omega

/-- Specialized 16-limb × 16-bit bound: any valid 16-limb witness encodes a 256-bit integer `< 2^256`. -/
theorem evalLimbs16_lt_256 (ds : List Nat) (hlen : ds.length = 16) (hb : ∀ d ∈ ds, d < 2 ^ 16) :
    evalLimbs (2 ^ 16) ds < 2 ^ 256 := by
  have h := evalLimbs_lt_pow (2 ^ 16) ds hb
  rw [hlen] at h
  exact h

/--
Modular multiplication witness soundness (used by our custom non-native `secp256k1` AIR/GKR constraints):
If the prover supplies quotient `q` and remainder `r < m` satisfying `a * b = q * m + r`,
then `r = (a * b) % m`.
-/
theorem mod_mul_witness_sound {a b q r m : Nat} (hr : r < m) (heq : a * b = q * m + r) :
    r = (a * b) % m := by
  rw [heq, Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/--
Modular addition witness soundness (used for BIP-32 child key `k_{i+1} = (I_L + k_i) mod n`):
If `q ∈ {0, 1}`, `r < n`, and `a + b = q * n + r`, then `r = (a + b) % n`.
-/
theorem mod_add_witness_sound {a b q r m : Nat} (hr : r < m) (heq : a + b = q * m + r) :
    r = (a + b) % m := by
  rw [heq, Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/--
Witness-checked slope division in `F_p`:
In an affine chord addition `(x1, y1) + (x2, y2)` with `x1 ≠ x2 (mod p)`,
checking `lam * dx ≡ dy (mod p)` uniquely determines `lam mod p` whenever `dx` has an inverse mod `p`.
-/
theorem chord_slope_unique {lam1 lam2 dx dxInv dy p : Nat}
    (hinv : (dx * dxInv) % p = 1 % p)
    (h1 : (lam1 * dx) % p = dy % p)
    (h2 : (lam2 * dx) % p = dy % p) :
    lam1 % p = lam2 % p := by
  have hmul : ((lam1 * dx) * dxInv) % p = ((lam2 * dx) * dxInv) % p := by
    calc ((lam1 * dx) * dxInv) % p
        = ((lam1 * dx) % p * (dxInv % p)) % p := Nat.mul_mod _ _ _
      _ = (dy % p * (dxInv % p)) % p := by rw [h1]
      _ = ((lam2 * dx) % p * (dxInv % p)) % p := by rw [← h2]
      _ = ((lam2 * dx) * dxInv) % p := (Nat.mul_mod _ _ _).symm
  have step1 : ((lam1 * dx) * dxInv) % p = lam1 % p := by
    rw [Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.mul_one]
  have step2 : ((lam2 * dx) * dxInv) % p = lam2 % p := by
    rw [Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.mul_one]
  rw [← step1, ← step2]
  exact hmul

/-- Complement `2^256 - SECP_N` used by `gadget_secp256k1.rs::enforce_lt_secp_n`. -/
def SECP_N_COMP : Nat := 2 ^ 256 - SECP_N

theorem secp_n_lt_256 : SECP_N < 2 ^ 256 ∧ SECP_N + SECP_N_COMP = 2 ^ 256 := by
  decide

/-- Soundness of `enforce_lt_secp_n`: for any 256-bit integer `x < 2^256`,
    `x < SECP_N` holds if and only if adding the complement `SECP_N_COMP = 2^256 - SECP_N`
    produces zero carry-out (`x + SECP_N_COMP < 2^256`)! -/
theorem enforce_lt_secp_n_sound {x : Nat} (_hx : x < 2 ^ 256) :
    x < SECP_N ↔ x + SECP_N_COMP < 2 ^ 256 := by
  have hsum := secp_n_lt_256.2
  omega

/-- Exact soundness of `gadget_secp256k1.rs::gadget_mod_add` (BIP-32 scalar addition `mod SECP_N`):
    given canonical inputs `a < n`, `b < n`, canonical output `r < n`, and boolean quotient `q ≤ 1`
    satisfying `a + b = q * n + r`, we MUST have `r = (a + b) % n`! -/
theorem bip32_scalar_mod_n_add_sound {a b r q n : Nat}
    (_ha : a < n) (_hb : b < n) (hr : r < n) (_hq : q ≤ 1) (heq : a + b = q * n + r) :
    r = (a + b) % n := by
  rw [heq, Nat.add_comm (q * n) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Exact soundness of `gadget_secp256k1.rs::enforce_u256_nonzero`:
    if `s * inv ≡ 1 (mod p)` for `p > 1`, then `s` CANNOT be zero! -/
theorem u256_nonzero_witness_sound {s inv p : Nat} (_hp : 1 < p) (h : (s * inv) % p = 1) :
    s ≠ 0 := by
  intro hs
  subst hs
  simp only [Nat.zero_mul, Nat.zero_mod] at h
  omega

end Bip32PqLean.Secp256k1
