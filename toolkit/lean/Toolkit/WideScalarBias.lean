/-!
# Wide-Draw Modular Reduction Statistical Distance (`Toolkit.WideScalarBias`)

Pure Lean 4 (zero Mathlib, zero `Classical.choice`) adaptation of `Roasbeef/libp521`'s
`lean/WideScalar.lean` and `lean-vcv/P521WideChallenge.lean`.

Quantifies the exact statistical bias (total variation distance) when sampling a uniform
integer in `[0, M)` (e.g., `M = 256^k` from `k` uniform XOF bytes) and reducing modulo a
group order `n`:

  `TV(U([0, M)) mod n, U([0, n))) = (r * (n - r)) / (n * M)`,  where `r = M % n`.

For NIST P-521 (`n = 0x01ff...6409`), because `2^521 - n ≈ 2^258.51`, a 66-byte draw
(`M = 256^66`) achieves exact TV distance in `(2^-263, 2^-262)` — saving an entire 136-byte
SHAKE256 squeeze in BIP-32 compared to the generic RFC 9380 98-byte draw (`(2^-266, 2^-265)`).
-/

namespace Toolkit.WideScalarBias

set_option exponentiation.threshold 2048

/-- Count how many `x ∈ [0, m)` satisfy Boolean predicate `test`. -/
def hits (m : Nat) (test : Nat → Bool) : Nat :=
  (List.range m).countP test

private theorem hits_congr {m : Nat} {a b : Nat → Bool} (h : ∀ i < m, a i = b i) :
    hits m a = hits m b := by
  unfold hits
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr (fun i hi => h i (List.mem_range.mp hi)))

private theorem split_hits (d q r : Nat) (test : Nat → Bool) :
    hits (d * q + r) (fun x => test (x % d)) =
      hits (d * q) (fun x => test (x % d)) + hits r (fun x => test (x % d)) := by
  unfold hits
  rw [List.range_add, List.countP_append, List.countP_map]
  simp only [Function.comp_def, Nat.mul_add_mod]

/-- **Exact Residue Counting Identity:**
    Among `0..M-1`, the count of integers whose residue mod `n` satisfies `test` is
    exactly `(M / n) * hits n test + hits (M % n) test`. -/
theorem residue_hits (m n : Nat) (hn : 0 < n) (test : Nat → Bool) :
    hits m (fun x => test (x % n)) = (m / n) * hits n test + hits (m % n) test := by
  have mod_hits (r : Nat) (hr : r ≤ n) : hits r (fun x => test (x % n)) = hits r test := by
    apply hits_congr
    intro x hx
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hr)]
  have full : ∀ q : Nat, hits (n * q) (fun x => test (x % n)) = q * hits n test := by
    intro q
    induction q with
    | zero => simp [hits]
    | succ q ih =>
      rw [Nat.mul_succ, split_hits, ih, mod_hits n (Nat.le_refl _), Nat.succ_mul]
  have hDecomp : n * (m / n) + m % n = m := Nat.div_add_mod m n
  conv => lhs; rw [← hDecomp]
  rw [split_hits, full (m / n), mod_hits (m % n) (Nat.le_of_lt (Nat.mod_lt m hn))]

private theorem hits_le (m : Nat) (test : Nat → Bool) : hits m test ≤ m := by
  simpa only [hits, List.length_range] using
    (List.countP_le_length (p := test) (l := List.range m))

/-- **Exact Universal Total Variation Bound (Cross-Multiplied over `Nat`, Zero Rationals):**
    For EVERY Boolean event `test` on `Z/nZ`, letting `r = M % n`, the difference between
    `Pr_{x ← [0, M)}[test (x % n)]` and `Pr_{y ← [0, n)}[test y]` is bounded by
    `r * (n - r) / (n * M)` (which is tight and achieved on `test := (· < r)`):
      `|n * hits M (test ∘ mod n) - M * hits n test| ≤ r * (n - r)`. -/
theorem wide_tv_exact (m n : Nat) (hn : 0 < n) (test : Nat → Bool) :
    n * hits m (fun x => test (x % n)) ≤ m * hits n test + (m % n) * (n - m % n) ∧
    m * hits n test ≤ n * hits m (fun x => test (x % n)) + (m % n) * (n - m % n) := by
  let r := m % n
  let hN := hits n test
  let hR := hits r test
  have hrLt : r < n := Nat.mod_lt m hn
  have hDecomp : m = n * (m / n) + r := (Nat.div_add_mod m n).symm
  have hRes := residue_hits m n hn test
  let hTail := (List.range (n - r)).countP (fun i => test (r + i))
  have hSplitN : hN = hR + hTail := by
    have hAdd : r + (n - r) = n := Nat.add_sub_of_le (Nat.le_of_lt hrLt)
    change hits n test = hits r test + (List.range (n - r)).countP (fun i => test (r + i))
    unfold hits
    conv => lhs; rw [← hAdd, List.range_add, List.countP_append, List.countP_map]
    rfl
  have hRLe : hR ≤ r := hits_le r test
  have hTailLe : hTail ≤ n - r := by
    simpa only [hTail, List.length_range] using
      (List.countP_le_length (p := fun i => test (r + i)) (l := List.range (n - r)))
  rw [hRes]
  have hLHS : n * ((m / n) * hN + hR) = n * (m / n) * hN + (r + (n - r)) * hR := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt hrLt), Nat.mul_add, Nat.mul_assoc]
  have hRHS : m * hN = n * (m / n) * hN + r * (hR + hTail) := by
    conv => lhs; rw [hDecomp]
    rw [Nat.add_mul, hSplitN]
  have h1 : (n - r) * hR ≤ r * (n - r) := by
    rw [Nat.mul_comm r (n - r)]
    exact Nat.mul_le_mul_left (n - r) hRLe
  have h2 : r * hTail ≤ r * (n - r) :=
    Nat.mul_le_mul_left r hTailLe
  change n * (m / n * hN + hR) ≤ m * hN + r * (n - r) ∧
         m * hN ≤ n * (m / n * hN + hR) + r * (n - r)
  rw [hLHS, hRHS, Nat.add_mul, Nat.mul_add]
  constructor <;> omega

/-- NIST P-521 group order `n`. -/
def P521_N : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/-- Bitcoin `secp256k1` group order `n`. -/
def SECP256K1_N : Nat :=
  0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

/-- **Kernel-Verified P-521 66-Byte vs 98-Byte Draw Comparison (`Roasbeef/libp521`):**
    Exact cross-multiplied inequalities proving:
    - 66-byte draw (`256^66 mod P521_N`): `TV ∈ (2^-263, 2^-262)`
    - 98-byte draw (`256^98 mod P521_N`): `TV ∈ (2^-266, 2^-265)`
    - `secp256k1` 32-byte draw (`256^32 mod SECP256K1_N`): `TV ∈ (2^-128, 2^-127)` -/
theorem curve_wide_draw_tv_bounds :
    let m66 := 256 ^ 66
    let r66 := m66 % P521_N
    let m98 := 256 ^ 98
    let r98 := m98 % P521_N
    let m32 := 256 ^ 32
    let r32 := m32 % SECP256K1_N
    m66 / P521_N = 128 ∧
    r66 = 128 * (2 ^ 521 - P521_N) ∧
    r66 * (P521_N - r66) * 2 ^ 262 < P521_N * m66 ∧
    P521_N * m66 < r66 * (P521_N - r66) * 2 ^ 263 ∧
    r98 * (P521_N - r98) * 2 ^ 265 < P521_N * m98 ∧
    P521_N * m98 < r98 * (P521_N - r98) * 2 ^ 266 ∧
    r32 * (SECP256K1_N - r32) * 2 ^ 127 < SECP256K1_N * m32 ∧
    SECP256K1_N * m32 < r32 * (SECP256K1_N - r32) * 2 ^ 128 := by
  decide +kernel

end Toolkit.WideScalarBias
