import Bip32PqLean.KoalaBear
import Bip32PqLean.FieldSecp256k1

/-!
# Kernel-Checked Primality Certificates (`KOALA_P`, `SECP_P`, `SECP_N`)

Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, constructive `[propext, Quot.sound]`)
machine-checked Pratt/Lucas primality certificates for all three prime moduli used in `bip32-pq-opt`:
- `koala_p_prime : IsPrime KOALA_P` (`2^31 - 2^24 + 1 = 2,130,706,433`)
- `secp_n_prime  : IsPrime SECP_N`  (256-bit `secp256k1` group order, 13-node Pratt/Lucas tree)
- `secp_p_prime  : IsPrime SECP_P`  (256-bit `secp256k1` field prime, 11-node Pratt/Lucas tree)
-/

namespace Bip32PqLean.Primality

open Bip32PqLean.KoalaBear
open Bip32PqLean.Secp256k1

/-! ### 1. Pure-Lean Primality Definition, Euclid's Lemma & Trial Division Verifier -/

/-- Pure-Lean definition of primality over `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/--
  **Theorem (Euclid's Lemma — Pure Lean 4):**
  If `p` is prime and `p ∣ x * y`, then `p ∣ x ∨ p ∣ y`.
-/
theorem isPrime_dvd_mul {p x y : Nat} (hp : IsPrime p) (h : p ∣ x * y) :
    p ∣ x ∨ p ∣ y := by
  have hGcdDvd : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
  rcases hp.2 (Nat.gcd p x) hGcdDvd with h1 | hpEq
  · right
    have hCop : Nat.Coprime p x := h1
    exact hCop.dvd_of_dvd_mul_left h
  · left
    rw [← hpEq]
    exact Nat.gcd_dvd_right p x

/--
  **Theorem (Prime Divisibility of a List Product):**
  If `p` is prime and `p ∣ xs.prod`, then `p` divides some element `q ∈ xs`.
-/
theorem isPrime_dvd_listProd {p : Nat} (hp : IsPrime p) {xs : List Nat} (h : p ∣ xs.prod) :
    ∃ q ∈ xs, p ∣ q := by
  induction xs with
  | nil =>
    simp only [List.prod_nil] at h
    have hLe : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have hp1 := hp.1
    omega
  | cons q rest ih =>
    rw [List.prod_cons] at h
    rcases isPrime_dvd_mul hp h with hq | hRest
    · exact ⟨q, List.mem_cons_self .., hq⟩
    · rcases ih hRest with ⟨r, hrMem, hpr⟩
      exact ⟨r, List.mem_cons_of_mem q hrMem, hpr⟩

/--
  **Theorem (Prime Dividing Prime Implies Equality):**
  If `p` and `q` are both prime and `p ∣ q`, then `p = q`.
-/
theorem isPrime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  rcases hq.2 p hd with h1 | hEq
  · have hp1 := hp.1
    omega
  · exact hEq

/-- Bounded trial-division helper checking that no `d ∈ [lo, lo + fuel)` with `d * d ≤ p` divides `p`. -/
def noDivisorGo (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, fuel + 1 =>
      if p < lo * lo then true
      else decide (p % lo ≠ 0) && noDivisorGo p (lo + 1) fuel

private theorem noDivisorGo_spec (p : Nat) :
    ∀ (fuel lo : Nat),
      noDivisorGo p lo fuel = true →
      ∀ k : Nat, lo ≤ k → k < lo + fuel → k * k ≤ p → p % k ≠ 0
  | 0, lo, _, k, hLo, hHi, _ => by omega
  | fuel + 1, lo, hOk, k, hLo, hHi, hSq => by
    unfold noDivisorGo at hOk
    by_cases hStop : p < lo * lo
    · have hMulLe : lo * lo ≤ k * k := Nat.mul_le_mul hLo hLo
      omega
    · simp only [hStop, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hOk
      rcases Nat.eq_or_lt_of_le hLo with rfl | hLt
      · exact hOk.1
      · exact noDivisorGo_spec p fuel (lo + 1) hOk.2 k (by omega) (by omega) hSq

/-- Kernel-computable trial-division primality check for primes strictly below `(bound + 2)^2`. -/
def smallPrimeOk (p : Nat) (bound : Nat) : Bool :=
  decide (1 < p) && decide (p < (bound + 2) * (bound + 2)) && noDivisorGo p 2 bound

/--
  **Theorem (Soundness of Trial Division `smallPrimeOk`):**
  If `smallPrimeOk p bound = true`, then `IsPrime p`.
-/
theorem isPrime_of_smallPrimeOk {p bound : Nat} (h : smallPrimeOk p bound = true) :
    IsPrime p := by
  unfold smallPrimeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hp1, hpBound⟩, hNoDiv⟩
  refine ⟨hp1, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      rcases hd with ⟨k, hk⟩
      have hdPos : 0 < d := by
        cases d with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hkPos : 0 < k := by
        cases k with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hdGe2 : 2 ≤ d := by omega
      have hkGe2 : 2 ≤ k := by
        rcases Nat.eq_or_lt_of_le hkPos with hk1 | hkGt1
        · rw [← hk1, Nat.mul_one] at hk
          exact absurd hk.symm hdp
        · omega
      have hMinCheck : ∀ m : Nat, 2 ≤ m → m ∣ p → m * m ≤ p → False := by
        intro m hm2 hmDvd hmSq
        have hmLt : m < bound + 2 := by
          by_cases hLt : m < bound + 2
          · exact hLt
          · exfalso
            have hGe : bound + 2 ≤ m := by omega
            have hSqGe : (bound + 2) * (bound + 2) ≤ m * m := Nat.mul_le_mul hGe hGe
            omega
        have hNe0 : p % m ≠ 0 :=
          noDivisorGo_spec p bound 2 hNoDiv m hm2 (by omega) hmSq
        exact hNe0 (Nat.mod_eq_zero_of_dvd hmDvd)
      rcases Nat.le_total d k with hdk | hkd
      · exact hMinCheck d hdGe2 ⟨k, hk⟩ (by rw [hk]; exact Nat.mul_le_mul_left d hdk)
      · exact hMinCheck k hkGe2 ⟨d, by rw [Nat.mul_comm]; exact hk⟩
          (by rw [hk]; exact Nat.mul_le_mul_right k hkd)

/-! ### 2. Fuel-Parameterized Modular Exponentiation & Pure-Lean Lucas Primality Converse -/

/-- Fuel-parameterized binary-squaring modular exponentiation (`acc * b^e mod m`). -/
def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
      powModGo m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

private theorem pow_mod_eq (m b : Nat) : ∀ k : Nat, (b % m) ^ k % m = b ^ k % m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_eq m b k, Nat.mod_mod, ← Nat.mul_mod]

/--
  **Theorem (Exact Correctness of `powModGo` over Pure `Nat`):**
  Whenever `e < 2 ^ f`, `powModGo m f b e acc % m = (acc * b ^ e) % m`.
-/
theorem powModGo_eq (m : Nat) :
    ∀ (f b e acc : Nat), e < 2 ^ f → powModGo m f b e acc % m = (acc * b ^ e) % m
  | 0, b, e, acc, hLt => by
    have he0 : e = 0 := by simp at hLt; omega
    subst he0
    simp [powModGo]
  | f + 1, b, e, acc, hLt => by
    unfold powModGo
    have hHalfLt : e / 2 < 2 ^ f := by
      rw [Nat.pow_succ] at hLt
      omega
    rw [powModGo_eq m f (b * b % m) (e / 2) _ hHalfLt]
    have hSqPow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      have hSq : b * b = b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hSq, ← Nat.pow_mul]
    have hBaseMod : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [pow_mod_eq, hSqPow]
    by_cases hOdd : e % 2 = 1
    · simp only [hOdd, ↓reduceIte]
      have hDecomp : e = 2 * (e / 2) + 1 := by omega
      calc ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
          = ((acc * b % m % m) * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ m
        _ = ((acc * b % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod, hBaseMod]
        _ = ((acc * b) * b ^ (2 * (e / 2))) % m := (Nat.mul_mod _ _ m).symm
        _ = (acc * (b ^ (2 * (e / 2)) * b)) % m := by
            rw [Nat.mul_assoc, Nat.mul_comm b (b ^ (2 * (e / 2)))]
        _ = (acc * b ^ (2 * (e / 2) + 1)) % m := by rw [← Nat.pow_succ]
        _ = (acc * b ^ e) % m := by rw [← hDecomp]
    · simp only [hOdd, ↓reduceIte]
      have hDecomp : e = 2 * (e / 2) := by omega
      calc (acc * (b * b % m) ^ (e / 2)) % m
          = ((acc % m) * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ m
        _ = ((acc % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [hBaseMod]
        _ = (acc * b ^ (2 * (e / 2))) % m := (Nat.mul_mod _ _ m).symm
        _ = (acc * b ^ e) % m := by rw [← hDecomp]

/-- Kernel-computable Lucas primality certificate checker. -/
def lucasOk (p fuel a : Nat) (qs : List Nat) : Bool :=
  decide (1 < p) &&
  decide (qs.prod = p - 1) &&
  decide (p - 1 < 2 ^ fuel) &&
  decide (powModGo p fuel a (p - 1) 1 % p = 1) &&
  qs.all (fun q => decide (0 < q) && decide (powModGo p fuel a ((p - 1) / q) 1 % p ≠ 1))

/-! #### Constructive Finite Pigeonhole (`fin_inj_surj` & `fin_inj_le`) -/

private def finSwap {n : Nat} (z : Fin (n + 1)) (w : Fin (n + 1)) : Fin (n + 1) :=
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  if w = last then z else if w = z then last else w

private theorem finSwap_invol {n : Nat} (z w : Fin (n + 1)) :
    finSwap z (finSwap z w) = w := by
  unfold finSwap
  dsimp only
  by_cases h1 : w = ⟨n, Nat.lt_succ_self n⟩
  · subst h1
    simp only [↓reduceIte]
    by_cases hz : z = ⟨n, Nat.lt_succ_self n⟩
    · simp [hz]
    · simp [hz]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w = z
    · subst h2
      simp only [↓reduceIte]
    · simp [h1, h2]

private theorem finSwap_self {n : Nat} (z : Fin (n + 1)) :
    finSwap z z = ⟨n, Nat.lt_succ_self n⟩ := by
  unfold finSwap
  dsimp only
  by_cases hz : z = ⟨n, Nat.lt_succ_self n⟩
  · simp [hz]
  · simp [hz]

private theorem finSwap_inj {n : Nat} (z : Fin (n + 1)) :
    Function.Injective (finSwap z) := by
  intro x y h
  have h1 := congrArg (finSwap z) h
  rwa [finSwap_invol, finSwap_invol] at h1

/--
  **Theorem (Constructive Finite Pigeonhole — Injective Implies Surjective on `Fin n`):**
  Every injective function `f : Fin n → Fin n` is surjective.
-/
theorem fin_inj_surj :
    ∀ {n : Nat} (f : Fin n → Fin n), Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | n + 1, f, hfInj => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let z : Fin (n + 1) := f last
    let f' : Fin (n + 1) → Fin (n + 1) := fun x => finSwap z (f x)
    have hf'Inj : Function.Injective f' := fun x y h => hfInj (finSwap_inj z h)
    have hf'Last : f' last = last := finSwap_self z
    have hLt : ∀ x : Fin n, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
      intro x
      have hNe : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
        intro hEq
        have hX := hf'Inj (hEq.trans hf'Last.symm)
        have hVal := congrArg Fin.val hX
        dsimp only [last] at hVal
        omega
      have hValNe : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := by
        intro hEq
        apply hNe
        exact Fin.ext hEq
      have hBound := (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      omega
    let g : Fin n → Fin n := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hLt x⟩
    have hgInj : Function.Injective g := by
      intro x y h
      have hVal : (g x).val = (g y).val := congrArg Fin.val h
      dsimp only [g] at hVal
      have hEq := hf'Inj (Fin.ext hVal)
      have hXVal : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)).val =
          (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (n + 1)).val := congrArg Fin.val hEq
      exact Fin.ext hXVal
    have hgSurj : Function.Surjective g := fin_inj_surj g hgInj
    intro y
    let y' : Fin (n + 1) := finSwap z y
    by_cases hyLast : y' = last
    · refine ⟨last, ?_⟩
      have h1 : finSwap z (f last) = finSwap z y := hf'Last.trans hyLast.symm
      exact finSwap_inj z h1
    · have hyValNe : y'.val ≠ n := fun hEq => hyLast (Fin.ext hEq)
      have hyLt : y'.val < n := by have := y'.isLt; omega
      rcases hgSurj ⟨y'.val, hyLt⟩ with ⟨x, hx⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have hVal : (g x).val = y'.val := congrArg Fin.val hx
      dsimp only [g] at hVal
      have hEq : finSwap z (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = finSwap z y := Fin.ext hVal
      exact finSwap_inj z hEq

/--
  **Theorem (Constructive Finite Pigeonhole — Injective Implies `m ≤ n`):**
  If there exists an injection `f : Fin m → Fin n`, then `m ≤ n`.
-/
theorem fin_inj_le :
    ∀ {n m : Nat} (f : Fin m → Fin n), Function.Injective f → m ≤ n
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, m + 1, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | n + 1, 0, _, _ => Nat.zero_le (n + 1)
  | n + 1, m + 1, f, hfInj => by
    let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let lastN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let z : Fin (n + 1) := f lastM
    let f' : Fin (m + 1) → Fin (n + 1) := fun x => finSwap z (f x)
    have hf'Inj : Function.Injective f' := fun x y h => hfInj (finSwap_inj z h)
    have hf'Last : f' lastM = lastN := finSwap_self z
    have hLt : ∀ x : Fin m, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
      intro x
      have hNe : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ lastN := by
        intro hEq
        have hX := hf'Inj (hEq.trans hf'Last.symm)
        have hVal := congrArg Fin.val hX
        dsimp only [lastM] at hVal
        omega
      have hValNe : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n :=
        fun hEq => hNe (Fin.ext hEq)
      have hBound := (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      omega
    let g : Fin m → Fin n := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hLt x⟩
    have hgInj : Function.Injective g := by
      intro x y h
      have hVal : (g x).val = (g y).val := congrArg Fin.val h
      dsimp only [g] at hVal
      have hEq := hf'Inj (Fin.ext hVal)
      have hXVal : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)).val =
          (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (m + 1)).val := congrArg Fin.val hEq
      exact Fin.ext hXVal
    have hRec : m ≤ n := fin_inj_le g hgInj
    omega

/-! #### Constructive Minimal Order & Smallest Prime Divisor Helpers -/

private def minOrderFrom (p a : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if a ^ d % p = 1 then d else minOrderFrom p a (d + 1) fuel

private theorem minOrderFrom_ge (p a : Nat) :
    ∀ (fuel d : Nat), d ≤ minOrderFrom p a d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold minOrderFrom
    split
    · exact Nat.le_refl d
    · have h := minOrderFrom_ge p a fuel (d + 1); omega

private theorem minOrderFrom_min (p a : Nat) :
    ∀ (fuel d k : Nat), d ≤ k → k < minOrderFrom p a d fuel → a ^ k % p ≠ 1
  | 0, d, k, hGe, hLt => by unfold minOrderFrom at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold minOrderFrom at hLt
    by_cases hd : a ^ d % p = 1
    · simp only [hd, ↓reduceIte] at hLt
      omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | hGt
      · exact hd
      · exact minOrderFrom_min p a fuel (d + 1) k (by omega) hLt

private theorem minOrderFrom_hit (p a : Nat) :
    ∀ (fuel d : Nat),
      (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ a ^ k % p = 1) →
      minOrderFrom p a d fuel ≤ d + fuel ∧ a ^ (minOrderFrom p a d fuel) % p = 1
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold minOrderFrom
    by_cases hd : a ^ d % p = 1
    · rw [if_pos hd]
      exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := minOrderFrom_hit p a fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

private def smallestDivFrom (n : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if n % d = 0 then d else smallestDivFrom n (d + 1) fuel

private theorem smallestDivFrom_ge (n : Nat) :
    ∀ (fuel d : Nat), d ≤ smallestDivFrom n d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold smallestDivFrom
    split
    · exact Nat.le_refl d
    · have h := smallestDivFrom_ge n fuel (d + 1); omega

private theorem smallestDivFrom_min (n : Nat) :
    ∀ (fuel d k : Nat), d ≤ k → k < smallestDivFrom n d fuel → n % k ≠ 0
  | 0, d, k, hGe, hLt => by unfold smallestDivFrom at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold smallestDivFrom at hLt
    by_cases hd : n % d = 0
    · simp only [hd, ↓reduceIte] at hLt
      omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | hGt
      · exact hd
      · exact smallestDivFrom_min n fuel (d + 1) k (by omega) hLt

private theorem smallestDivFrom_hit (n : Nat) :
    ∀ (fuel d : Nat),
      (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ n % k = 0) →
      smallestDivFrom n d fuel ≤ d + fuel ∧ n % (smallestDivFrom n d fuel) = 0
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold smallestDivFrom
    by_cases hd : n % d = 0
    · rw [if_pos hd]
      exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := smallestDivFrom_hit n fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

/-- Every integer `n > 1` admits a prime divisor `q ∣ n`. -/
private theorem exists_prime_dvd {n : Nat} (hn : 1 < n) : ∃ q : Nat, IsPrime q ∧ q ∣ n := by
  let q := smallestDivFrom n 2 (n - 2)
  have hGe : 2 ≤ q := smallestDivFrom_ge n (n - 2) 2
  have hHit := smallestDivFrom_hit n (n - 2) 2 ⟨n, by omega, by omega, Nat.mod_self n⟩
  have hDvd : q ∣ n := Nat.dvd_of_mod_eq_zero hHit.2
  refine ⟨q, ⟨by omega, ?_⟩, hDvd⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdq : d = q
    · exact Or.inr hdq
    · exfalso
      have hdPos : 0 < d := by
        cases d with
        | zero =>
          rcases hd with ⟨k, hk⟩
          simp at hk
          omega
        | succ _ => exact Nat.succ_pos _
      have hdLe : d ≤ q := Nat.le_of_dvd (by omega) hd
      have hNotDvd := smallestDivFrom_min n (n - 2) 2 d (by omega) (by omega)
      exact hNotDvd (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd hDvd))

/--
  **Theorem (Pure-Lean Lucas Primality Converse — ZERO Mathlib, ZERO `ZMod`):**
  If every factor `q ∈ qs` is prime and `lucasOk p fuel a qs = true`, then `IsPrime p`.
-/
theorem prime_of_lucasOk {p fuel a : Nat} {qs : List Nat}
    (hq : ∀ q ∈ qs, IsPrime q) (h : lucasOk p fuel a qs = true) :
    IsPrime p := by
  unfold lucasOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hp1, hProd⟩, hFuel⟩, hFermatGo⟩, hLucasGo⟩
  have hFermat : a ^ (p - 1) % p = 1 := by
    have hEq := powModGo_eq p fuel a (p - 1) 1 hFuel
    rw [Nat.one_mul] at hEq
    exact hEq.symm.trans hFermatGo
  have hLucas : ∀ q ∈ qs, 0 < q ∧ a ^ ((p - 1) / q) % p ≠ 1 := by
    intro q hqMem
    have hqOk := hLucasGo q hqMem
    have hqPos : 0 < q := hqOk.1
    have hDivLt : (p - 1) / q < 2 ^ fuel :=
      Nat.lt_of_le_of_lt (Nat.div_le_self (p - 1) q) hFuel
    have hEq := powModGo_eq p fuel a ((p - 1) / q) 1 hDivLt
    rw [Nat.one_mul] at hEq
    refine ⟨hqPos, ?_⟩
    rw [← hEq]
    exact hqOk.2
  -- Step 1: `Nat.Coprime a p` from `a^(p-1) % p = 1`.
  have hCop : Nat.Coprime a p := by
    let g := Nat.gcd a p
    have hgA : g ∣ a := Nat.gcd_dvd_left a p
    have hgP : g ∣ p := Nat.gcd_dvd_right a p
    have hPowDvd : g ∣ a ^ (p - 1) := by
      have hSub : p - 1 = (p - 2) + 1 := by omega
      rw [hSub, Nat.pow_succ]
      exact Nat.dvd_trans hgA (Nat.dvd_mul_left a (a ^ (p - 2)))
    have hModDvd : g ∣ a ^ (p - 1) % p := by
      have hDivMod : p * (a ^ (p - 1) / p) + a ^ (p - 1) % p = a ^ (p - 1) :=
        Nat.div_add_mod (a ^ (p - 1)) p
      have hLeft : g ∣ p * (a ^ (p - 1) / p) :=
        Nat.dvd_trans hgP (Nat.dvd_mul_right p _)
      exact (Nat.dvd_add_right hLeft).mp (hDivMod.symm ▸ hPowDvd)
    rw [hFermat] at hModDvd
    exact Nat.eq_one_of_dvd_one hModDvd
  -- Step 2: Minimal multiplicative order `ord` of `a` mod `p`.
  let ord := minOrderFrom p a 1 (p - 2)
  have hOrdGe1 : 1 ≤ ord := minOrderFrom_ge p a (p - 2) 1
  have hOrdHit := minOrderFrom_hit p a (p - 2) 1 ⟨p - 1, by omega, by omega, hFermat⟩
  have hOrdLe : ord ≤ p - 1 := by omega
  have hOrdPow : a ^ ord % p = 1 := hOrdHit.2
  have hOrdMin : ∀ k : Nat, 1 ≤ k → k < ord → a ^ k % p ≠ 1 :=
    fun k hk1 hkLt => minOrderFrom_min p a (p - 2) 1 k hk1 hkLt
  -- Step 3: `ord ∣ m` whenever `a ^ m % p = 1`.
  have hOrdDvd : ∀ m : Nat, a ^ m % p = 1 → ord ∣ m := by
    intro m hm
    have hPowMul : ∀ t : Nat, a ^ (ord * t) % p = 1 := by
      intro t
      rw [Nat.pow_mul, ← pow_mod_eq p (a ^ ord) t, hOrdPow, Nat.one_pow, Nat.mod_eq_of_lt hp1]
    have hRemEq : a ^ (m % ord) % p = 1 := by
      have hSplit : m = ord * (m / ord) + m % ord := (Nat.div_add_mod m ord).symm
      have h1 : a ^ m % p = ((a ^ (ord * (m / ord)) % p) * (a ^ (m % ord) % p)) % p := by
        calc a ^ m % p
            = a ^ (ord * (m / ord) + m % ord) % p := by rw [← hSplit]
          _ = (a ^ (ord * (m / ord)) * a ^ (m % ord)) % p := by rw [Nat.pow_add]
          _ = ((a ^ (ord * (m / ord)) % p) * (a ^ (m % ord) % p)) % p := Nat.mul_mod _ _ p
      rw [hm, hPowMul (m / ord), Nat.one_mul, Nat.mod_mod] at h1
      exact h1.symm
    have hRemLt : m % ord < ord := Nat.mod_lt m (by omega)
    by_cases hRem0 : m % ord = 0
    · exact Nat.dvd_of_mod_eq_zero hRem0
    · exact absurd hRemEq (hOrdMin (m % ord) (by omega) hRemLt)
  -- Step 4: Prove `ord = p - 1`.
  have hOrdEq : ord = p - 1 := by
    by_cases hEq : ord = p - 1
    · exact hEq
    · exfalso
      have hOrdLt : ord < p - 1 := by omega
      have hDvdPm1 : ord ∣ p - 1 := hOrdDvd (p - 1) hFermat
      rcases hDvdPm1 with ⟨r, hr⟩
      have hrGt1 : 1 < r := by
        by_cases hGt1 : 1 < r
        · exact hGt1
        · rcases Nat.eq_zero_or_pos r with rfl | hrPos
          · simp at hr; omega
          · have hr1 : r = 1 := by omega
            rw [hr1, Nat.mul_one] at hr
            omega
      rcases exists_prime_dvd hrGt1 with ⟨q, hqPrime, hqDvdR⟩
      rcases hqDvdR with ⟨s, hs⟩
      have hPm1Factor : p - 1 = q * (ord * s) := by
        rw [hr, hs, Nat.mul_left_comm]
      have hqDvdProd : q ∣ qs.prod := by
        rw [hProd]
        exact ⟨ord * s, hPm1Factor⟩
      rcases isPrime_dvd_listProd hqPrime hqDvdProd with ⟨q', hq'Mem, hqq'⟩
      have hqEq : q = q' := isPrime_eq_of_dvd hqPrime (hq q' hq'Mem) hqq'
      have hqMem : q ∈ qs := hqEq ▸ hq'Mem
      have hqPos : 0 < q := by have := hqPrime.1; omega
      have hDivEq : (p - 1) / q = ord * s := by
        rw [hPm1Factor, Nat.mul_div_cancel_left (ord * s) hqPos]
      have hPowOne : a ^ ((p - 1) / q) % p = 1 := by
        rw [hDivEq, Nat.pow_mul, ← pow_mod_eq p (a ^ ord) s, hOrdPow, Nat.one_pow,
            Nat.mod_eq_of_lt hp1]
      exact (hLucas q hqMem).2 hPowOne
  -- Step 5: Construct well-defined injective `f : Fin (p - 1) → Fin (p - 1)`, `k ↦ (a^k % p) - 1`.
  have hPowNeZero : ∀ k : Nat, a ^ k % p ≠ 0 := by
    intro k h0
    have hDvd : p ∣ a ^ k := Nat.dvd_of_mod_eq_zero h0
    have hCopK : Nat.Coprime (a ^ k) p := Nat.Coprime.pow_left k hCop
    have hP1 : p ∣ 1 := by
      have : p ∣ Nat.gcd (a ^ k) p := Nat.dvd_gcd hDvd (Nat.dvd_refl p)
      rwa [hCopK] at this
    have hLe : p ≤ 1 := Nat.le_of_dvd (by decide) hP1
    omega
  let f : Fin (p - 1) → Fin (p - 1) := fun k =>
    ⟨a ^ k.val % p - 1, by
      have hLt : a ^ k.val % p < p := Nat.mod_lt _ (by omega)
      have hNe : a ^ k.val % p ≠ 0 := hPowNeZero k.val
      omega⟩
  have hfInj : Function.Injective f := by
    intro i j hij
    have hModEq : a ^ i.val % p = a ^ j.val % p := by
      have hVal := congrArg Fin.val hij
      dsimp only [f] at hVal
      have hiNe := hPowNeZero i.val
      have hjNe := hPowNeZero j.val
      omega
    have hNoLt : ∀ x y : Fin (p - 1), x.val < y.val → a ^ x.val % p = a ^ y.val % p → False := by
      intro x y hxy hEq
      have hInvMul : (a ^ (p - 1 - x.val) * (a ^ x.val % p)) % p =
          (a ^ (p - 1 - x.val) * (a ^ y.val % p)) % p := by rw [hEq]
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.pow_add, ← Nat.pow_add] at hInvMul
      have hExpL : p - 1 - x.val + x.val = p - 1 := by have := x.isLt; omega
      have hExpR : p - 1 - x.val + y.val = (p - 1) + (y.val - x.val) := by
        have := x.isLt; omega
      rw [hExpL, hFermat, hExpR, Nat.pow_add, Nat.mul_mod, hFermat, Nat.one_mul, Nat.mod_mod] at hInvMul
      have hDiffPos : 1 ≤ y.val - x.val := by omega
      have hDiffLt : y.val - x.val < ord := by rw [hOrdEq]; have := y.isLt; omega
      exact hOrdMin (y.val - x.val) hDiffPos hDiffLt hInvMul.symm
    rcases Nat.lt_trichotomy i.val j.val with hLt | hEq | hGt
    · exact absurd hModEq (hNoLt i j hLt)
    · exact Fin.ext hEq
    · exact absurd hModEq.symm (hNoLt j i hGt)
  -- Step 6: Surjectivity via constructive finite pigeonhole.
  have hfSurj : Function.Surjective f := fin_inj_surj f hfInj
  -- Step 7: Every `d` with `1 ≤ d < p` is coprime to `p`, hence `IsPrime p`.
  refine ⟨hp1, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hdPos : 0 < d := by
        cases d with
        | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hdLe : d ≤ p := Nat.le_of_dvd (by omega) hd
      have hdLt : d < p := by omega
      rcases hfSurj ⟨d - 1, by omega⟩ with ⟨k, hk⟩
      have hPowEqD : a ^ k.val % p = d := by
        have hVal := congrArg Fin.val hk
        dsimp only [f] at hVal
        have hkNe := hPowNeZero k.val
        omega
      have hdDvdPow : d ∣ a ^ k.val := by
        have hSplit : p * (a ^ k.val / p) + a ^ k.val % p = a ^ k.val :=
          Nat.div_add_mod (a ^ k.val) p
        rw [← hSplit, hPowEqD]
        exact Nat.dvd_add (Nat.dvd_trans hd (Nat.dvd_mul_right p _)) (Nat.dvd_refl d)
      have hCopK : Nat.Coprime (a ^ k.val) p := Nat.Coprime.pow_left k.val hCop
      have hdDvd1 : d ∣ 1 := by
        have : d ∣ Nat.gcd (a ^ k.val) p := Nat.dvd_gcd hdDvdPow hd
        rwa [hCopK] at this
      exact hd1 (Nat.eq_one_of_dvd_one hdDvd1)


/-! #### 4a. Trial-Division Leaf Primes (All `≤ 41,201`, Checked via `smallPrimeOk` + `decide +kernel`) -/

private theorem prime_2     : IsPrime 2     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_3     : IsPrime 3     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_5     : IsPrime 5     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_7     : IsPrime 7     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_11    : IsPrime 11    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_17    : IsPrime 17    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_19    : IsPrime 19    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_29    : IsPrime 29    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_31    : IsPrime 31    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_41    : IsPrime 41    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_53    : IsPrime 53    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_59    : IsPrime 59    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_97    : IsPrime 97    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_101   : IsPrime 101   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_109   : IsPrime 109   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_113   : IsPrime 113   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_127   : IsPrime 127   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_149   : IsPrime 149   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_239   : IsPrime 239   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_293   : IsPrime 293   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_461   : IsPrime 461   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_631   : IsPrime 631   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_797   : IsPrime 797   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_971   : IsPrime 971   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_1373  : IsPrime 1373  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_1627  : IsPrime 1627  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_1871  : IsPrime 1871  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2011  : IsPrime 2011  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2621  : IsPrime 2621  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2657  : IsPrime 2657  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2731  : IsPrime 2731  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2861  : IsPrime 2861  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_4051  : IsPrime 4051  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_4423  : IsPrime 4423  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_5323  : IsPrime 5323  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_7723  : IsPrime 7723  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_9349  : IsPrime 9349  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_13441 : IsPrime 13441 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_16699 : IsPrime 16699 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_20113 : IsPrime 20113 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_24809 : IsPrime 24809 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_28181 : IsPrime 28181 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_41201 : IsPrime 41201 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)

/-! #### 4b. Bonus 1: KoalaBear Base Field Prime `KOALA_P = 2^31 - 2^24 + 1 = 2,130,706,433` -/

/--
  **Theorem (KoalaBear Base Field Primality):**
  Kernel-checked Lucas certificate for `KOALA_P = 2^31 - 2^24 + 1 = 2,130,706,433`
  (`a = 3`, `p - 1 = 2^24 * 127`).
-/
theorem koala_p_prime : IsPrime KOALA_P := by
  unfold KOALA_P
  refine prime_of_lucasOk (fuel := 32) (a := 3)
    (qs := List.replicate 24 2 ++ [127]) ?_ (by decide +kernel)
  intro q hq
  rcases List.mem_append.mp hq with h2 | h127
  · rw [List.eq_of_mem_replicate h2]; exact prime_2
  · simp only [List.mem_singleton] at h127; rw [h127]; exact prime_127

/-! #### 4c. Main 1: `secp256k1` Group Order `SECP_N` (13-Node Pratt/Lucas Tree) & `instPrimeSecpN` -/

private theorem secpN_node_85831 : IsPrime 85831 := by
  refine prime_of_lucasOk (fuel := 18) (a := 3) (qs := [2, 3, 5, 2861]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2861

private theorem secpN_node_120233 : IsPrime 120233 := by
  refine prime_of_lucasOk (fuel := 18) (a := 3) (qs := [2, 2, 2, 7, 19, 113]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_113

private theorem secpN_node_305873 : IsPrime 305873 := by
  refine prime_of_lucasOk (fuel := 20) (a := 3) (qs := [2, 2, 2, 2, 7, 2731]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_2731

private theorem secpN_node_1627771 : IsPrime 1627771 := by
  refine prime_of_lucasOk (fuel := 22) (a := 3) (qs := [2, 3, 5, 29, 1871]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_1871

private theorem secpN_node_4681609 : IsPrime 4681609 := by
  refine prime_of_lucasOk (fuel := 24) (a := 23) (qs := [2, 2, 2, 3, 97, 2011]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_2011

private theorem secpN_node_44706919 : IsPrime 44706919 := by
  refine prime_of_lucasOk (fuel := 27) (a := 6) (qs := [2, 3, 797, 9349]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_797
  · exact prime_9349

private theorem secpN_node_545358713 : IsPrime 545358713 := by
  refine prime_of_lucasOk (fuel := 31) (a := 5) (qs := [2, 2, 2, 41, 59, 28181]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_59
  · exact prime_28181

private theorem secpN_node_297159362677 : IsPrime 297159362677 := by
  refine prime_of_lucasOk (fuel := 40) (a := 2) (qs := [2, 2, 3, 3, 11, 461, 1627771]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_461
  · exact secpN_node_1627771

private theorem secpN_node_107361793816595537 : IsPrime 107361793816595537 := by
  refine prime_of_lucasOk (fuel := 58) (a := 3)
    (qs := [2, 2, 2, 2, 16699, 85831, 4681609]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_16699
  · exact secpN_node_85831
  · exact secpN_node_4681609

private theorem secpN_node_174723607534414371449 : IsPrime 174723607534414371449 := by
  refine prime_of_lucasOk (fuel := 69) (a := 3)
    (qs := [2, 2, 2, 17, 59, 4051, 120233, 44706919]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_59
  · exact prime_4051
  · exact secpN_node_120233
  · exact secpN_node_44706919

private theorem secpN_node_29047611873442575647497758179 :
    IsPrime 29047611873442575647497758179 := by
  refine prime_of_lucasOk (fuel := 96) (a := 2)
    (qs := [2, 293, 305873, 545358713, 297159362677]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_293
  · exact secpN_node_305873
  · exact secpN_node_545358713
  · exact secpN_node_297159362677

private theorem secpN_node_341948486974166000522343609283189 :
    IsPrime 341948486974166000522343609283189 := by
  refine prime_of_lucasOk (fuel := 110) (a := 2)
    (qs := [2, 2, 3, 3, 3, 109, 29047611873442575647497758179]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_109
  · exact secpN_node_29047611873442575647497758179

/--
  **Main Theorem (`secp256k1` Group Order Primality):**
  Complete 13-node kernel-checked (`decide +kernel`) Pratt/Lucas certificate proving
  that the Bitcoin `secp256k1` group order `SECP_N` is prime — ZERO Mathlib, ZERO axioms!
-/
theorem secp_n_prime : IsPrime SECP_N := by
  refine prime_of_lucasOk (fuel := 257) (a := 7)
    (qs := [2, 2, 2, 2, 2, 2, 3, 149, 631,
            107361793816595537, 174723607534414371449,
            341948486974166000522343609283189]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_149
  · exact prime_631
  · exact secpN_node_107361793816595537
  · exact secpN_node_174723607534414371449
  · exact secpN_node_341948486974166000522343609283189


/-! #### 4d. Bonus 2: `secp256k1` Base Field Prime `SECP_P = 2^256 - 2^32 - 977` (11-Node Tree) -/

private theorem secpP_node_96557 : IsPrime 96557 := by
  refine prime_of_lucasOk (fuel := 18) (a := 2) (qs := [2, 2, 101, 239]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_101
  · exact prime_239

private theorem secpP_node_1206781 : IsPrime 1206781 := by
  refine prime_of_lucasOk (fuel := 22) (a := 10) (qs := [2, 2, 3, 5, 20113]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_20113

private theorem secpP_node_7240687 : IsPrime 7240687 := by
  refine prime_of_lucasOk (fuel := 24) (a := 3) (qs := [2, 3, 1206781]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact secpP_node_1206781

private theorem secpP_node_13331831 : IsPrime 13331831 := by
  refine prime_of_lucasOk (fuel := 25) (a := 13) (qs := [2, 5, 971, 1373]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_971
  · exact prime_1373

private theorem secpP_node_107590001 : IsPrime 107590001 := by
  refine prime_of_lucasOk (fuel := 28) (a := 3)
    (qs := [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_29
  · exact prime_53

private theorem secpP_node_173378833005251801 : IsPrime 173378833005251801 := by
  refine prime_of_lucasOk (fuel := 59) (a := 6)
    (qs := [2, 2, 2, 5, 5, 2621, 24809, 13331831]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_2621
  · exact prime_24809
  · exact secpP_node_13331831

private theorem secpP_node_22149492674086928081353 :
    IsPrime 22149492674086928081353 := by
  refine prime_of_lucasOk (fuel := 76) (a := 5)
    (qs := [2, 2, 2, 3, 5323, 173378833005251801]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5323
  · exact secpP_node_173378833005251801

private theorem secpP_node_132896956044521568488119 :
    IsPrime 132896956044521568488119 := by
  refine prime_of_lucasOk (fuel := 78) (a := 6)
    (qs := [2, 3, 22149492674086928081353]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact secpP_node_22149492674086928081353

private theorem secpP_node_255515944373312847190720520512484175977 :
    IsPrime 255515944373312847190720520512484175977 := by
  refine prime_of_lucasOk (fuel := 129) (a := 3)
    (qs := [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001]) ?_
    (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_1627
  · exact prime_2657
  · exact prime_4423
  · exact prime_41201
  · exact secpP_node_96557
  · exact secpP_node_7240687
  · exact secpP_node_107590001

private theorem secpP_node_205115282021455665897114700593932402728804164701536103180137503955397371 :
    IsPrime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  refine prime_of_lucasOk (fuel := 238) (a := 10)
    (qs := [2, 3, 5, 29, 29, 31, 7723,
            132896956044521568488119,
            255515944373312847190720520512484175977]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_29
  · exact prime_31
  · exact prime_7723
  · exact secpP_node_132896956044521568488119
  · exact secpP_node_255515944373312847190720520512484175977

/--
  **Theorem (`secp256k1` Base Field Primality):**
  Complete 11-node kernel-checked (`decide +kernel`) Pratt/Lucas certificate proving
  that the Bitcoin `secp256k1` base field prime `SECP_P = 2^256 - 2^32 - 977` is prime.
-/
theorem secp_p_prime : IsPrime SECP_P := by
  refine prime_of_lucasOk (fuel := 257) (a := 3)
    (qs := [2, 3, 7, 13441,
            205115282021455665897114700593932402728804164701536103180137503955397371]) ?_
    (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13441
  · exact secpP_node_205115282021455665897114700593932402728804164701536103180137503955397371


end Bip32PqLean.Primality
