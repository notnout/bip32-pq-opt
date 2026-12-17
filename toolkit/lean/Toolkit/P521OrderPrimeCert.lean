/-!
# Zero-Mathlib Kernel-Checked Primality Certificate for NIST P-521 Group Order (`P521_N`)

Pure Lean 4 (zero Mathlib, zero `VCVio`, zero `sorry`, zero `native_decide`, zero
`Classical.choice` — axioms `[propext, Quot.sound]` only!).

Extracts the complete 63-node Pratt/Lucas factorization tree of `P521_N - 1` from
`Roasbeef/libp521` (`lean/PrimeN.lean`) and proves `IsPrime P521_N` directly inside Lean's
kernel via `decide +kernel` using fuel-parameterized binary modular exponentiation (`powModGo`).

Note: `P521_N - 1 = 2^3 * 7 * 11 * 1283 * 1458105463 * 1647781915921980690468599 * p118`,
where `p118` is a 118-digit prime whose predecessor factors completely into smaller primes down
to `≤ 97`. This directly discharges `[PrimeOrder P521_N]` without needing ECPP or Mathlib.
-/

namespace Toolkit.P521OrderPrimeCert

/-- Pure-Lean primality predicate over `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma in pure Lean 4. -/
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

theorem isPrime_dvd_pow {p q : Nat} (hp : IsPrime p) : ∀ k : Nat, p ∣ q ^ k → p ∣ q
  | 0, h => by
    have hLe : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact isPrime_dvd_pow hp k h1
    · exact h2

def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (q, k) :: rest => q ^ k * prodPow rest

theorem isPrime_dvd_prodPow {p : Nat} (hp : IsPrime p) :
    ∀ {qs : List (Nat × Nat)}, p ∣ prodPow qs → ∃ qk ∈ qs, p ∣ qk.1
  | [], h => by
    have hLe : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | (q, k) :: rest, h => by
    simp only [prodPow] at h
    rcases isPrime_dvd_mul hp h with hPow | hRest
    · exact ⟨(q, k), List.mem_cons_self .., isPrime_dvd_pow hp k hPow⟩
    · rcases isPrime_dvd_prodPow hp hRest with ⟨qk, hMem, hDvd⟩
      exact ⟨qk, List.mem_cons_of_mem _ hMem, hDvd⟩

theorem isPrime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  rcases hq.2 p hd with h1 | hEq
  · have := hp.1; omega
  · exact hEq

/-! ### Trial Division for Small Leaf Primes (`≤ 97`) -/

def noDivisorGo (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, fuel + 1 =>
      if p < lo * lo then true
      else decide (p % lo ≠ 0) && noDivisorGo p (lo + 1) fuel

private theorem noDivisorGo_spec (p : Nat) :
    ∀ (fuel lo : Nat), noDivisorGo p lo fuel = true →
      ∀ k : Nat, lo ≤ k → k < lo + fuel → k * k ≤ p → p % k ≠ 0
  | 0, _, _, _, hLo, hHi, _ => by omega
  | fuel + 1, lo, hOk, k, hLo, hHi, hSq => by
    unfold noDivisorGo at hOk
    by_cases hStop : p < lo * lo
    · have : lo * lo ≤ k * k := Nat.mul_le_mul hLo hLo
      omega
    · simp only [hStop, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hOk
      rcases Nat.eq_or_lt_of_le hLo with rfl | hLt
      · exact hOk.1
      · exact noDivisorGo_spec p fuel (lo + 1) hOk.2 k (by omega) (by omega) hSq

def smallPrimeOk (p bound : Nat) : Bool :=
  decide (1 < p) && decide (p < (bound + 2) * (bound + 2)) && noDivisorGo p 2 bound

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
      have hdPos : 0 < d := by cases d with | zero => simp at hk; omega | succ _ => exact Nat.succ_pos _
      have hkPos : 0 < k := by cases k with | zero => simp at hk; omega | succ _ => exact Nat.succ_pos _
      have hdGe2 : 2 ≤ d := by omega
      have hkGe2 : 2 ≤ k := by
        rcases Nat.eq_or_lt_of_le hkPos with hk1 | _
        · rw [← hk1, Nat.mul_one] at hk; exact absurd hk.symm hdp
        · omega
      have hMin : ∀ m : Nat, 2 ≤ m → m ∣ p → m * m ≤ p → False := by
        intro m hm2 hmDvd hmSq
        have hmLt : m < bound + 2 := by
          by_cases hLt : m < bound + 2
          · exact hLt
          · exfalso
            have hGe : bound + 2 ≤ m := by omega
            have := Nat.mul_le_mul hGe hGe
            omega
        exact noDivisorGo_spec p bound 2 hNoDiv m hm2 (by omega) hmSq (Nat.mod_eq_zero_of_dvd hmDvd)
      rcases Nat.le_total d k with hdk | hkd
      · exact hMin d hdGe2 ⟨k, hk⟩ (by rw [hk]; exact Nat.mul_le_mul_left d hdk)
      · exact hMin k hkGe2 ⟨d, by rw [Nat.mul_comm]; exact hk⟩ (by rw [hk]; exact Nat.mul_le_mul_right k hkd)

/-! ### Binary Modular Exponentiation & Constructive Lucas Converse -/

def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
      powModGo m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

private theorem pow_mod_eq (m b : Nat) : ∀ k : Nat, (b % m) ^ k % m = b ^ k % m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_eq m b k, Nat.mod_mod, ← Nat.mul_mod]

theorem powModGo_eq (m : Nat) :
    ∀ (f b e acc : Nat), e < 2 ^ f → powModGo m f b e acc % m = (acc * b ^ e) % m
  | 0, _, e, acc, hLt => by
    have he0 : e = 0 := by simp at hLt; omega
    subst he0; simp [powModGo]
  | f + 1, b, e, acc, hLt => by
    unfold powModGo
    have hHalf : e / 2 < 2 ^ f := by rw [Nat.pow_succ] at hLt; omega
    rw [powModGo_eq m f (b * b % m) (e / 2) _ hHalf]
    have hSqPow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      have : b * b = b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      rw [this, ← Nat.pow_mul]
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

private def finSwap {n : Nat} (z w : Fin (n + 1)) : Fin (n + 1) :=
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  if w = last then z else if w = z then last else w

private theorem finSwap_invol {n : Nat} (z w : Fin (n + 1)) :
    finSwap z (finSwap z w) = w := by
  unfold finSwap; dsimp only
  by_cases h1 : w = ⟨n, Nat.lt_succ_self n⟩
  · subst h1; simp only [↓reduceIte]; by_cases hz : z = ⟨n, Nat.lt_succ_self n⟩ <;> simp [hz]
  · simp only [h1, ↓reduceIte]; by_cases h2 : w = z
    · subst h2; simp only [↓reduceIte]
    · simp [h1, h2]

private theorem finSwap_self {n : Nat} (z : Fin (n + 1)) :
    finSwap z z = ⟨n, Nat.lt_succ_self n⟩ := by
  unfold finSwap; dsimp only; by_cases hz : z = ⟨n, Nat.lt_succ_self n⟩ <;> simp [hz]

private theorem finSwap_inj {n : Nat} (z : Fin (n + 1)) : Function.Injective (finSwap z) := by
  intro x y h; have h1 := congrArg (finSwap z) h; rwa [finSwap_invol, finSwap_invol] at h1

private theorem fin_inj_surj :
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
        have hVal := congrArg Fin.val (hf'Inj (hEq.trans hf'Last.symm))
        dsimp only [last] at hVal; omega
      have hValNe : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := fun hEq => hNe (Fin.ext hEq)
      have := (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt; omega
    let g : Fin n → Fin n := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hLt x⟩
    have hgInj : Function.Injective g := by
      intro x y h
      have hVal : (g x).val = (g y).val := congrArg Fin.val h
      dsimp only [g] at hVal
      have hEq := hf'Inj (Fin.ext hVal)
      have hXVal : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)).val =
          (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (n + 1)).val := congrArg Fin.val hEq
      exact Fin.ext hXVal
    have hgSurj := fin_inj_surj g hgInj
    intro y
    let y' := finSwap z y
    by_cases hyLast : y' = last
    · exact ⟨last, finSwap_inj z (hf'Last.trans hyLast.symm)⟩
    · have hyValNe : y'.val ≠ n := fun hEq => hyLast (Fin.ext hEq)
      have hyLt : y'.val < n := by have := y'.isLt; omega
      rcases hgSurj ⟨y'.val, hyLt⟩ with ⟨x, hx⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have hVal : (g x).val = y'.val := congrArg Fin.val hx
      dsimp only [g] at hVal
      have hEq : finSwap z (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = finSwap z y := Fin.ext hVal
      exact finSwap_inj z hEq

private def minOrderFrom (p a : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if a ^ d % p = 1 then d else minOrderFrom p a (d + 1) fuel

private theorem minOrderFrom_ge (p a : Nat) : ∀ (fuel d : Nat), d ≤ minOrderFrom p a d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold minOrderFrom; split
    · exact Nat.le_refl d
    · have := minOrderFrom_ge p a fuel (d + 1); omega

private theorem minOrderFrom_min (p a : Nat) :
    ∀ (fuel d k : Nat), d ≤ k → k < minOrderFrom p a d fuel → a ^ k % p ≠ 1
  | 0, _, _, _, hLt => by unfold minOrderFrom at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold minOrderFrom at hLt
    by_cases hd : a ^ d % p = 1
    · simp only [hd, ↓reduceIte] at hLt; omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | _
      · exact hd
      · exact minOrderFrom_min p a fuel (d + 1) k (by omega) hLt

private theorem minOrderFrom_hit (p a : Nat) :
    ∀ (fuel d : Nat), (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ a ^ k % p = 1) →
      minOrderFrom p a d fuel ≤ d + fuel ∧ a ^ (minOrderFrom p a d fuel) % p = 1
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold minOrderFrom
    by_cases hd : a ^ d % p = 1
    · rw [if_pos hd]; exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := minOrderFrom_hit p a fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

private def smallestDivFrom (n : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if n % d = 0 then d else smallestDivFrom n (d + 1) fuel

private theorem smallestDivFrom_ge (n : Nat) : ∀ (fuel d : Nat), d ≤ smallestDivFrom n d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold smallestDivFrom; split
    · exact Nat.le_refl d
    · have := smallestDivFrom_ge n fuel (d + 1); omega

private theorem smallestDivFrom_min (n : Nat) :
    ∀ (fuel d k : Nat), d ≤ k → k < smallestDivFrom n d fuel → n % k ≠ 0
  | 0, _, _, _, hLt => by unfold smallestDivFrom at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold smallestDivFrom at hLt
    by_cases hd : n % d = 0
    · simp only [hd, ↓reduceIte] at hLt; omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | _
      · exact hd
      · exact smallestDivFrom_min n fuel (d + 1) k (by omega) hLt

private theorem smallestDivFrom_hit (n : Nat) :
    ∀ (fuel d : Nat), (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ n % k = 0) →
      smallestDivFrom n d fuel ≤ d + fuel ∧ n % (smallestDivFrom n d fuel) = 0
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold smallestDivFrom
    by_cases hd : n % d = 0
    · rw [if_pos hd]; exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := smallestDivFrom_hit n fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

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
      have hdPos : 0 < d := by cases d with | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega | succ _ => exact Nat.succ_pos _
      have hdLe : d ≤ q := Nat.le_of_dvd (by omega) hd
      exact smallestDivFrom_min n (n - 2) 2 d (by omega) (by omega)
        (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd hDvd))

/-- Kernel-computable Lucas primality verifier over prime-power factorizations `[(q_i, k_i)]`. -/
def lucasPowOk (p fuel a : Nat) (qs : List (Nat × Nat)) : Bool :=
  decide (1 < p) &&
  decide (prodPow qs = p - 1) &&
  decide (p - 1 < 2 ^ fuel) &&
  decide (powModGo p fuel a (p - 1) 1 % p = 1) &&
  qs.all (fun qk => decide (0 < qk.1) && decide (powModGo p fuel a ((p - 1) / qk.1) 1 % p ≠ 1))

/-- **Pure-Lean Lucas Primality Converse (Prime-Power Form):**
    If every `(q, k) ∈ qs` has `IsPrime q` and `lucasPowOk p fuel a qs = true`, then `IsPrime p`. -/
theorem prime_of_lucasPowOk {p fuel a : Nat} {qs : List (Nat × Nat)}
    (hq : ∀ qk ∈ qs, IsPrime qk.1) (h : lucasPowOk p fuel a qs = true) :
    IsPrime p := by
  unfold lucasPowOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hp1, hProd⟩, hFuel⟩, hFermatGo⟩, hLucasGo⟩
  have hFermat : a ^ (p - 1) % p = 1 := by
    have hEq := powModGo_eq p fuel a (p - 1) 1 hFuel
    rw [Nat.one_mul] at hEq
    exact hEq.symm.trans hFermatGo
  have hLucas : ∀ qk ∈ qs, 0 < qk.1 ∧ a ^ ((p - 1) / qk.1) % p ≠ 1 := by
    intro qk hMem
    have hqOk := hLucasGo qk hMem
    have hDivLt : (p - 1) / qk.1 < 2 ^ fuel :=
      Nat.lt_of_le_of_lt (Nat.div_le_self (p - 1) qk.1) hFuel
    have hEq := powModGo_eq p fuel a ((p - 1) / qk.1) 1 hDivLt
    rw [Nat.one_mul] at hEq
    exact ⟨hqOk.1, by rw [← hEq]; exact hqOk.2⟩
  have hCop : Nat.Coprime a p := by
    let g := Nat.gcd a p
    have hgA : g ∣ a := Nat.gcd_dvd_left a p
    have hgP : g ∣ p := Nat.gcd_dvd_right a p
    have hPowDvd : g ∣ a ^ (p - 1) := by
      have hSub : p - 1 = (p - 2) + 1 := by omega
      rw [hSub, Nat.pow_succ]
      exact Nat.dvd_trans hgA (Nat.dvd_mul_left a _)
    have hModDvd : g ∣ a ^ (p - 1) % p := by
      have hDivMod : p * (a ^ (p - 1) / p) + a ^ (p - 1) % p = a ^ (p - 1) :=
        Nat.div_add_mod (a ^ (p - 1)) p
      exact (Nat.dvd_add_right (Nat.dvd_trans hgP (Nat.dvd_mul_right p _))).mp
        (hDivMod.symm ▸ hPowDvd)
    rw [hFermat] at hModDvd
    exact Nat.eq_one_of_dvd_one hModDvd
  let ord := minOrderFrom p a 1 (p - 2)
  have hOrdGe1 : 1 ≤ ord := minOrderFrom_ge p a (p - 2) 1
  have hOrdHit := minOrderFrom_hit p a (p - 2) 1 ⟨p - 1, by omega, by omega, hFermat⟩
  have hOrdLe : ord ≤ p - 1 := by have := hOrdHit.1; omega
  have hOrdPow : a ^ ord % p = 1 := hOrdHit.2
  have hOrdMin : ∀ k : Nat, 1 ≤ k → k < ord → a ^ k % p ≠ 1 :=
    fun k hk1 hkLt => minOrderFrom_min p a (p - 2) 1 k hk1 hkLt
  have hOrdDvd : ∀ m : Nat, a ^ m % p = 1 → ord ∣ m := by
    intro m hm
    have hPowMul : ∀ t : Nat, a ^ (ord * t) % p = 1 := fun t => by
      rw [Nat.pow_mul, ← pow_mod_eq p (a ^ ord) t, hOrdPow, Nat.one_pow, Nat.mod_eq_of_lt hp1]
    have hRemEq : a ^ (m % ord) % p = 1 := by
      have hSplit : m = ord * (m / ord) + m % ord := (Nat.div_add_mod m ord).symm
      have h1 : a ^ m % p = ((a ^ (ord * (m / ord)) % p) * (a ^ (m % ord) % p)) % p := by
        calc a ^ m % p = a ^ (ord * (m / ord) + m % ord) % p := by rw [← hSplit]
          _ = (a ^ (ord * (m / ord)) * a ^ (m % ord)) % p := by rw [Nat.pow_add]
          _ = ((a ^ (ord * (m / ord)) % p) * (a ^ (m % ord) % p)) % p := Nat.mul_mod _ _ p
      rw [hm, hPowMul (m / ord), Nat.one_mul, Nat.mod_mod] at h1
      exact h1.symm
    have hRemLt : m % ord < ord := Nat.mod_lt m (by omega)
    by_cases hRem0 : m % ord = 0
    · exact Nat.dvd_of_mod_eq_zero hRem0
    · exact absurd hRemEq (hOrdMin (m % ord) (by omega) hRemLt)
  have hOrdEq : ord = p - 1 := by
    by_cases hEq : ord = p - 1
    · exact hEq
    · exfalso
      rcases hOrdDvd (p - 1) hFermat with ⟨r, hr⟩
      have hrGt1 : 1 < r := by
        by_cases hGt1 : 1 < r
        · exact hGt1
        · rcases Nat.eq_zero_or_pos r with rfl | _
          · simp at hr; omega
          · have hr1 : r = 1 := by omega
            rw [hr1, Nat.mul_one] at hr; omega
      rcases exists_prime_dvd hrGt1 with ⟨q, hqPrime, ⟨s, hs⟩⟩
      have hPm1Factor : p - 1 = q * (ord * s) := by rw [hr, hs, Nat.mul_left_comm]
      have hqDvdProd : q ∣ prodPow qs := by rw [hProd]; exact ⟨ord * s, hPm1Factor⟩
      rcases isPrime_dvd_prodPow hqPrime hqDvdProd with ⟨qk, hqkMem, hqq'⟩
      have hqEq : q = qk.1 := isPrime_eq_of_dvd hqPrime (hq qk hqkMem) hqq'
      have hqPos : 0 < q := by have := hqPrime.1; omega
      have hDivEq : (p - 1) / q = ord * s := by
        rw [hPm1Factor, Nat.mul_div_cancel_left (ord * s) hqPos]
      have hPowOne : a ^ ((p - 1) / q) % p = 1 := by
        rw [hDivEq, Nat.pow_mul, ← pow_mod_eq p (a ^ ord) s, hOrdPow, Nat.one_pow,
            Nat.mod_eq_of_lt hp1]
      exact (hLucas qk hqkMem).2 (hqEq ▸ hPowOne)
  have hPowNeZero : ∀ k : Nat, a ^ k % p ≠ 0 := by
    intro k h0
    have hDvd : p ∣ a ^ k := Nat.dvd_of_mod_eq_zero h0
    have hCopK : Nat.Coprime (a ^ k) p := Nat.Coprime.pow_left k hCop
    have hP1 : p ∣ 1 := by
      have : p ∣ Nat.gcd (a ^ k) p := Nat.dvd_gcd hDvd (Nat.dvd_refl p)
      rwa [hCopK] at this
    have := Nat.le_of_dvd (by decide) hP1; omega
  let f : Fin (p - 1) → Fin (p - 1) := fun k =>
    ⟨a ^ k.val % p - 1, by
      have hPos : 0 < p := by omega
      have hLt : a ^ k.val % p < p := Nat.mod_lt (a ^ k.val) hPos
      have hNe : a ^ k.val % p ≠ 0 := hPowNeZero k.val
      omega⟩
  have hfInj : Function.Injective f := by
    intro i j hij
    have hModEq : a ^ i.val % p = a ^ j.val % p := by
      have hVal := congrArg Fin.val hij; dsimp only [f] at hVal
      have := hPowNeZero i.val; have := hPowNeZero j.val; omega
    have hNoLt : ∀ x y : Fin (p - 1), x.val < y.val → a ^ x.val % p = a ^ y.val % p → False := by
      intro x y hxy hEq
      have hInvMul : (a ^ (p - 1 - x.val) * (a ^ x.val % p)) % p =
          (a ^ (p - 1 - x.val) * (a ^ y.val % p)) % p := by rw [hEq]
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.pow_add, ← Nat.pow_add] at hInvMul
      have hExpL : p - 1 - x.val + x.val = p - 1 := by have := x.isLt; omega
      have hExpR : p - 1 - x.val + y.val = (p - 1) + (y.val - x.val) := by have := x.isLt; omega
      rw [hExpL, hFermat, hExpR, Nat.pow_add, Nat.mul_mod, hFermat, Nat.one_mul, Nat.mod_mod] at hInvMul
      exact hOrdMin (y.val - x.val) (by omega) (by rw [hOrdEq]; have := y.isLt; omega) hInvMul.symm
    rcases Nat.lt_trichotomy i.val j.val with hLt | hEq | hGt
    · exact absurd hModEq (hNoLt i j hLt)
    · exact Fin.ext hEq
    · exact absurd hModEq.symm (hNoLt j i hGt)
  have hfSurj := fin_inj_surj f hfInj
  refine ⟨hp1, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hdPos : 0 < d := by cases d with | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega | succ _ => exact Nat.succ_pos _
      have hdLt : d < p := by have := Nat.le_of_dvd (by omega) hd; omega
      rcases hfSurj ⟨d - 1, by omega⟩ with ⟨k, hk⟩
      have hPowEqD : a ^ k.val % p = d := by
        have hVal := congrArg Fin.val hk; dsimp only [f] at hVal
        have := hPowNeZero k.val; omega
      have hdDvdPow : d ∣ a ^ k.val := by
        have hSplit : p * (a ^ k.val / p) + a ^ k.val % p = a ^ k.val := Nat.div_add_mod _ p
        rw [← hSplit, hPowEqD]
        exact Nat.dvd_add (Nat.dvd_trans hd (Nat.dvd_mul_right p _)) (Nat.dvd_refl d)
      have hCopK : Nat.Coprime (a ^ k.val) p := Nat.Coprime.pow_left k.val hCop
      have hdDvd1 : d ∣ 1 := by
        have : d ∣ Nat.gcd (a ^ k.val) p := Nat.dvd_gcd hdDvdPow hd
        rwa [hCopK] at this
      exact hd1 (Nat.eq_one_of_dvd_one hdDvd1)

/-! ### NIST P-521 Group Order `P521_N` & 63-Node Kernel-Checked Pratt/Lucas Certificate -/

/-- NIST P-521 (`secp521r1`) group order `n`. -/
def P521_N : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192


private theorem p_2 : IsPrime 2 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_3 : IsPrime 3 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_5 : IsPrime 5 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_7 : IsPrime 7 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_11 : IsPrime 11 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_13 : IsPrime 13 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_17 : IsPrime 17 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_19 : IsPrime 19 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_23 : IsPrime 23 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_29 : IsPrime 29 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_31 : IsPrime 31 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_37 : IsPrime 37 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_41 : IsPrime 41 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_47 : IsPrime 47 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_53 : IsPrime 53 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_59 : IsPrime 59 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_61 : IsPrime 61 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_71 : IsPrime 71 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_73 : IsPrime 73 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_79 : IsPrime 79 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)
private theorem p_97 : IsPrime 97 := isPrime_of_smallPrimeOk (bound := 10) (by decide +kernel)

private theorem p_641 : IsPrime 641 := by
  apply prime_of_lucasPowOk (fuel := 10) (a := 3) (qs := [(2, 7), (5, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_5
  · decide +kernel

private theorem p_1283 : IsPrime 1283 := by
  apply prime_of_lucasPowOk (fuel := 11) (a := 2) (qs := [(2, 1), (641, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_641
  · decide +kernel

private theorem p_311 : IsPrime 311 := by
  apply prime_of_lucasPowOk (fuel := 9) (a := 17) (qs := [(2, 1), (5, 1), (31, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_31
  · decide +kernel

private theorem p_877 : IsPrime 877 := by
  apply prime_of_lucasPowOk (fuel := 10) (a := 2) (qs := [(2, 2), (3, 1), (73, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_73
  · decide +kernel

private theorem p_1458105463 : IsPrime 1458105463 := by
  apply prime_of_lucasPowOk (fuel := 31) (a := 3) (qs := [(2, 1), (3, 5), (11, 1), (311, 1), (877, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
    · exact p_311
    · exact p_877
  · decide +kernel

private theorem p_547 : IsPrime 547 := by
  apply prime_of_lucasPowOk (fuel := 10) (a := 2) (qs := [(2, 1), (3, 1), (7, 1), (13, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_13
  · decide +kernel

private theorem p_281 : IsPrime 281 := by
  apply prime_of_lucasPowOk (fuel := 9) (a := 3) (qs := [(2, 3), (5, 1), (7, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_7
  · decide +kernel

private theorem p_593 : IsPrime 593 := by
  apply prime_of_lucasPowOk (fuel := 10) (a := 3) (qs := [(2, 4), (37, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_37
  · decide +kernel

private theorem p_1187 : IsPrime 1187 := by
  apply prime_of_lucasPowOk (fuel := 11) (a := 2) (qs := [(2, 1), (593, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_593
  · decide +kernel

private theorem p_157 : IsPrime 157 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 5) (qs := [(2, 2), (3, 1), (13, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
  · decide +kernel

private theorem p_811 : IsPrime 811 := by
  apply prime_of_lucasPowOk (fuel := 10) (a := 3) (qs := [(2, 1), (3, 4), (5, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · decide +kernel

private theorem p_186406729 : IsPrime 186406729 := by
  apply prime_of_lucasPowOk (fuel := 28) (a := 7) (qs := [(2, 3), (3, 1), (61, 1), (157, 1), (811, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_61
    · exact p_157
    · exact p_811
  · decide +kernel

private theorem p_88599952463812275001 : IsPrime 88599952463812275001 := by
  apply prime_of_lucasPowOk (fuel := 67) (a := 11) (qs := [(2, 3), (3, 1), (5, 5), (19, 1), (281, 1), (1187, 1), (186406729, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_19
    · exact p_281
    · exact p_1187
    · exact p_186406729
  · decide +kernel

private theorem p_1647781915921980690468599 : IsPrime 1647781915921980690468599 := by
  apply prime_of_lucasPowOk (fuel := 81) (a := 13) (qs := [(2, 1), (17, 1), (547, 1), (88599952463812275001, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_17
    · exact p_547
    · exact p_88599952463812275001
  · decide +kernel

private theorem p_191 : IsPrime 191 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 19) (qs := [(2, 1), (5, 1), (19, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_19
  · decide +kernel

private theorem p_161969 : IsPrime 161969 := by
  apply prime_of_lucasPowOk (fuel := 18) (a := 3) (qs := [(2, 4), (53, 1), (191, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_53
    · exact p_191
  · decide +kernel

private theorem p_131 : IsPrime 131 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 2) (qs := [(2, 1), (5, 1), (13, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_13
  · decide +kernel

private theorem p_263 : IsPrime 263 := by
  apply prime_of_lucasPowOk (fuel := 9) (a := 5) (qs := [(2, 1), (131, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_131
  · decide +kernel

private theorem p_113 : IsPrime 113 := by
  apply prime_of_lucasPowOk (fuel := 7) (a := 3) (qs := [(2, 4), (7, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_7
  · decide +kernel

private theorem p_227 : IsPrime 227 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 2) (qs := [(2, 1), (113, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_113
  · decide +kernel

private theorem p_5449 : IsPrime 5449 := by
  apply prime_of_lucasPowOk (fuel := 13) (a := 7) (qs := [(2, 3), (3, 1), (227, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_227
  · decide +kernel

private theorem p_15601 : IsPrime 15601 := by
  apply prime_of_lucasPowOk (fuel := 14) (a := 23) (qs := [(2, 4), (3, 1), (5, 2), (13, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_13
  · decide +kernel

private theorem p_233 : IsPrime 233 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 3) (qs := [(2, 3), (29, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_29
  · decide +kernel

private theorem p_370471 : IsPrime 370471 := by
  apply prime_of_lucasPowOk (fuel := 19) (a := 3) (qs := [(2, 1), (3, 1), (5, 1), (53, 1), (233, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_53
    · exact p_233
  · decide +kernel

private theorem p_109 : IsPrime 109 := by
  apply prime_of_lucasPowOk (fuel := 7) (a := 6) (qs := [(2, 2), (3, 3)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_3
  · decide +kernel

private theorem p_241 : IsPrime 241 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 7) (qs := [(2, 4), (3, 1), (5, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · decide +kernel

private theorem p_14461 : IsPrime 14461 := by
  apply prime_of_lucasPowOk (fuel := 14) (a := 2) (qs := [(2, 2), (3, 1), (5, 1), (241, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_241
  · decide +kernel

private theorem p_229 : IsPrime 229 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 6) (qs := [(2, 2), (3, 1), (19, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_19
  · decide +kernel

private theorem p_133279 : IsPrime 133279 := by
  apply prime_of_lucasPowOk (fuel := 18) (a := 3) (qs := [(2, 1), (3, 1), (97, 1), (229, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_97
    · exact p_229
  · decide +kernel

private theorem p_659 : IsPrime 659 := by
  apply prime_of_lucasPowOk (fuel := 10) (a := 2) (qs := [(2, 1), (7, 1), (47, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_47
  · decide +kernel

private theorem p_9227 : IsPrime 9227 := by
  apply prime_of_lucasPowOk (fuel := 14) (a := 2) (qs := [(2, 1), (7, 1), (659, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_659
  · decide +kernel

private theorem p_421 : IsPrime 421 := by
  apply prime_of_lucasPowOk (fuel := 9) (a := 2) (qs := [(2, 2), (3, 1), (5, 1), (7, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_7
  · decide +kernel

private theorem p_65677 : IsPrime 65677 := by
  apply prime_of_lucasPowOk (fuel := 17) (a := 2) (qs := [(2, 2), (3, 1), (13, 1), (421, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_421
  · decide +kernel

private theorem p_257 : IsPrime 257 := by
  apply prime_of_lucasPowOk (fuel := 9) (a := 3) (qs := [(2, 8)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl; exact p_2
  · decide +kernel

private theorem p_1543 : IsPrime 1543 := by
  apply prime_of_lucasPowOk (fuel := 11) (a := 5) (qs := [(2, 1), (3, 1), (257, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_257
  · decide +kernel

private theorem p_92581 : IsPrime 92581 := by
  apply prime_of_lucasPowOk (fuel := 17) (a := 6) (qs := [(2, 2), (3, 1), (5, 1), (1543, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_1543
  · decide +kernel

private theorem p_10924559 : IsPrime 10924559 := by
  apply prime_of_lucasPowOk (fuel := 24) (a := 7) (qs := [(2, 1), (59, 1), (92581, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_59
    · exact p_92581
  · decide +kernel

private theorem p_3473195323567808068309 : IsPrime 3473195323567808068309 := by
  apply prime_of_lucasPowOk (fuel := 72) (a := 2) (qs := [(2, 2), (3, 2), (13, 1), (19, 1), (59, 1), (9227, 1), (65677, 1), (10924559, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_19
    · exact p_59
    · exact p_9227
    · exact p_65677
    · exact p_10924559
  · decide +kernel

private theorem p_144471089338257942164514676806340723 : IsPrime 144471089338257942164514676806340723 := by
  apply prime_of_lucasPowOk (fuel := 117) (a := 11) (qs := [(2, 1), (3, 2), (11, 1), (109, 1), (14461, 1), (133279, 1), (3473195323567808068309, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
    · exact p_109
    · exact p_14461
    · exact p_133279
    · exact p_3473195323567808068309
  · decide +kernel

private theorem p_20341 : IsPrime 20341 := by
  apply prime_of_lucasPowOk (fuel := 15) (a := 2) (qs := [(2, 2), (3, 2), (5, 1), (113, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_113
  · decide +kernel

private theorem p_10577321 : IsPrime 10577321 := by
  apply prime_of_lucasPowOk (fuel := 24) (a := 17) (qs := [(2, 3), (5, 1), (13, 1), (20341, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_13
    · exact p_20341
  · decide +kernel

private theorem p_6043 : IsPrime 6043 := by
  apply prime_of_lucasPowOk (fuel := 13) (a := 5) (qs := [(2, 1), (3, 1), (19, 1), (53, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_19
    · exact p_53
  · decide +kernel

private theorem p_495527 : IsPrime 495527 := by
  apply prime_of_lucasPowOk (fuel := 19) (a := 5) (qs := [(2, 1), (41, 1), (6043, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_41
    · exact p_6043
  · decide +kernel

private theorem p_6937379 : IsPrime 6937379 := by
  apply prime_of_lucasPowOk (fuel := 23) (a := 2) (qs := [(2, 1), (7, 1), (495527, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_495527
  · decide +kernel

private theorem p_101785224689 : IsPrime 101785224689 := by
  apply prime_of_lucasPowOk (fuel := 37) (a := 3) (qs := [(2, 4), (7, 1), (131, 1), (6937379, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_131
    · exact p_6937379
  · decide +kernel

private theorem p_181 : IsPrime 181 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 2) (qs := [(2, 2), (3, 2), (5, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · decide +kernel

private theorem p_10861 : IsPrime 10861 := by
  apply prime_of_lucasPowOk (fuel := 14) (a := 2) (qs := [(2, 2), (3, 1), (5, 1), (181, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_181
  · decide +kernel

private theorem p_17293 : IsPrime 17293 := by
  apply prime_of_lucasPowOk (fuel := 15) (a := 7) (qs := [(2, 2), (3, 1), (11, 1), (131, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
    · exact p_131
  · decide +kernel

private theorem p_8196883 : IsPrime 8196883 := by
  apply prime_of_lucasPowOk (fuel := 23) (a := 2) (qs := [(2, 1), (3, 1), (79, 1), (17293, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_79
    · exact p_17293
  · decide +kernel

private theorem p_43800962361397 : IsPrime 43800962361397 := by
  apply prime_of_lucasPowOk (fuel := 46) (a := 6) (qs := [(2, 2), (3, 1), (41, 1), (10861, 1), (8196883, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_41
    · exact p_10861
    · exact p_8196883
  · decide +kernel

private theorem p_193 : IsPrime 193 := by
  apply prime_of_lucasPowOk (fuel := 8) (a := 5) (qs := [(2, 6), (3, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact p_2
    · exact p_3
  · decide +kernel

private theorem p_127 : IsPrime 127 := by
  apply prime_of_lucasPowOk (fuel := 7) (a := 3) (qs := [(2, 1), (3, 2), (7, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
  · decide +kernel

private theorem p_777241 : IsPrime 777241 := by
  apply prime_of_lucasPowOk (fuel := 20) (a := 7) (qs := [(2, 3), (3, 2), (5, 1), (17, 1), (127, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_17
    · exact p_127
  · decide +kernel

private theorem p_277 : IsPrime 277 := by
  apply prime_of_lucasPowOk (fuel := 9) (a := 5) (qs := [(2, 2), (3, 1), (23, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_23
  · decide +kernel

private theorem p_17467 : IsPrime 17467 := by
  apply prime_of_lucasPowOk (fuel := 15) (a := 3) (qs := [(2, 1), (3, 1), (41, 1), (71, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_41
    · exact p_71
  · decide +kernel

private theorem p_19353437 : IsPrime 19353437 := by
  apply prime_of_lucasPowOk (fuel := 25) (a := 2) (qs := [(2, 2), (277, 1), (17467, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact p_2
    · exact p_277
    · exact p_17467
  · decide +kernel

private theorem p_60018716061994831 : IsPrime 60018716061994831 := by
  apply prime_of_lucasPowOk (fuel := 56) (a := 7) (qs := [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (777241, 1), (19353437, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_7
    · exact p_19
    · exact p_777241
    · exact p_19353437
  · decide +kernel

private theorem p_4239602065187190872179 : IsPrime 4239602065187190872179 := by
  apply prime_of_lucasPowOk (fuel := 72) (a := 2) (qs := [(2, 1), (3, 1), (61, 1), (193, 1), (60018716061994831, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_61
    · exact p_193
    · exact p_60018716061994831
  · decide +kernel

private theorem p_7427946019382605513260578233234962521 : IsPrime 7427946019382605513260578233234962521 := by
  apply prime_of_lucasPowOk (fuel := 123) (a := 3) (qs := [(2, 3), (5, 1), (43800962361397, 1), (4239602065187190872179, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_43800962361397
    · exact p_4239602065187190872179
  · decide +kernel

private theorem p_15994076126984618329123851002118749004583184815459808099 : IsPrime 15994076126984618329123851002118749004583184815459808099 := by
  apply prime_of_lucasPowOk (fuel := 184) (a := 2) (qs := [(2, 1), (10577321, 1), (101785224689, 1), (7427946019382605513260578233234962521, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_10577321
    · exact p_101785224689
    · exact p_7427946019382605513260578233234962521
  · decide +kernel

private theorem p_3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 : IsPrime 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 := by
  apply prime_of_lucasPowOk (fuel := 361) (a := 19) (qs := [(2, 1), (5, 1), (19, 1), (263, 1), (5449, 1), (15601, 1), (370471, 1), (144471089338257942164514676806340723, 1), (15994076126984618329123851002118749004583184815459808099, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_19
    · exact p_263
    · exact p_5449
    · exact p_15601
    · exact p_370471
    · exact p_144471089338257942164514676806340723
    · exact p_15994076126984618329123851002118749004583184815459808099
  · decide +kernel

private theorem p_3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 : IsPrime 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 := by
  apply prime_of_lucasPowOk (fuel := 391) (a := 3) (qs := [(2, 1), (3, 2), (11, 1), (31, 1), (161969, 1), (3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
    · exact p_31
    · exact p_161969
    · exact p_3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511
  · decide +kernel

private theorem p_6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449 : IsPrime 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449 := by
  apply prime_of_lucasPowOk (fuel := 521) (a := 3) (qs := [(2, 3), (7, 1), (11, 1), (1283, 1), (1458105463, 1), (1647781915921980690468599, 1), (3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943, 1)])
  · intro qk hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_11
    · exact p_1283
    · exact p_1458105463
    · exact p_1647781915921980690468599
    · exact p_3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943
  · decide +kernel

/-- **Theorem (NIST P-521 Group Order Primality — Zero Mathlib, Zero `Classical.choice`):**
    The 521-bit `secp521r1` group order `P521_N` is prime, certified in Lean's kernel via a
    complete 63-node Pratt/Lucas tree extracted from `Roasbeef/libp521`. -/
theorem p521_n_prime : IsPrime P521_N := p_6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449

end Toolkit.P521OrderPrimeCert
