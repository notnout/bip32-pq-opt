import Bip32PqLean.KoalaBear
import Bip32PqLean.Primality

/-!
# Conditional WHIR-STARK HVZK Mask-Oracle & Cyclic LogUp Blinding Proofs

Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`) formalization of the exact
zero-knowledge algebraic building blocks used in `rust/src/spartan_whir.rs`:
1. **Exact Finite-Space Distribution Equality (`exactDistEq`):**
   Two uniform finite sample lists induce the exact same probability weight on every predicate.
2. **Modular Additive One-Time Pad Bijection on `Fin p` & `(Fin p)^k`:**
   Adding any deterministic vector `v : List (Fin p)` to an independent uniform mask vector
   `ms ∈ (Fin p)^k` yields the exact uniform distribution on `(Fin p)^k` (witness-independent).
3. **Conditional KoalaBear `F_p` & `F_{p^5}` WHIR-STARK HVZK Mask-Oracle Theorems:**
   - `whir_koala_hvzk_mask_perfect_hiding`
   - `whir_koala_fp5_hvzk_mask_perfect_hiding`
   - `whir_full_rank_mask_perfect_hiding` (explicit full-rank pushforward hypothesis `hFullRank`)
   **Honest scope note:** Proves conditional HVZK under an independent uniform (or full-rank
   pushforward) mask distribution; full-rankness of `spartan_whir.rs`'s concrete 3.125%
   `subcube_blind_start` layout is empirically verified across 16 randomized query/challenge
   trials by `verify_whir_zk_joint_rank` in Rust.
4. **Cyclic Cancelling LogUp-GKR Blinding Pairs (`logup_cyclic_blind_cancels`):**
   Adding paired `(+(m / d), -(m / d))` entries leaves the LogUp fractional sum identically 0.
-/

namespace Bip32PqLean.HvzkMask

open Bip32PqLean.KoalaBear
open Bip32PqLean.Primality

/-- Exact finite-list distribution equality: for EVERY boolean distinguisher `D`,
    both lists have the same length and exact same count of accepting outcomes. -/
def exactDistEq {α : Type} (xs ys : List α) : Prop :=
  xs.length = ys.length ∧ ∀ (D : α → Bool), xs.countP D = ys.countP D

theorem exactDistEq_refl {α : Type} (xs : List α) : exactDistEq xs xs :=
  ⟨rfl, fun _ => rfl⟩

theorem exactDistEq_symm {α : Type} {xs ys : List α} (h : exactDistEq xs ys) :
    exactDistEq ys xs :=
  ⟨h.1.symm, fun D => (h.2 D).symm⟩

theorem exactDistEq_trans {α : Type} {xs ys zs : List α}
    (h1 : exactDistEq xs ys) (h2 : exactDistEq ys zs) : exactDistEq xs zs :=
  ⟨h1.1.trans h2.1, fun D => (h1.2 D).trans (h2.2 D)⟩

theorem exactDistEq_map {α β : Type} (f : α → β) {xs ys : List α} (h : exactDistEq xs ys) :
    exactDistEq (xs.map f) (ys.map f) := by
  refine ⟨by simp [h.1], fun D => ?_⟩
  rw [List.countP_map, List.countP_map]
  exact h.2 (D ∘ f)

/-- Cartesian product of two finite sample spaces. -/
def prodSpace {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

private theorem list_countP_flatMap {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map (fun a => (f a).countP p)).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

private theorem list_length_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem list_sum_replicate_eq {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega

theorem prodSpace_length {α β : Type} (xs : List α) (ys : List β) :
    (prodSpace xs ys).length = xs.length * ys.length := by
  unfold prodSpace
  rw [list_length_flatMap]
  have hmap : xs.map (fun a => (ys.map (fun b => (a, b))).length) = xs.map (fun _ => ys.length) := by
    congr 1; funext _; simp
  rw [hmap, list_sum_replicate_eq]

private theorem nodup_map_of_injOn {α β : Type} {f : α → β} {xs : List α}
    (hNodup : xs.Nodup) (hInj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hNodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hNodup.2 (fun x hx y hy => hInj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hMem
      rw [List.mem_map] at hMem
      rcases hMem with ⟨b, hb, hfb⟩
      have hab : b = a := hInj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
      subst hab
      exact hNodup.1 hb

private theorem list_countP_perm_of_bijection {α : Type} [DecidableEq α]
    (xs : List α) (f g : α → α)
    (hNodup : xs.Nodup)
    (hMem : ∀ x ∈ xs, f x ∈ xs)
    (hMemG : ∀ x ∈ xs, g x ∈ xs)
    (hFG : ∀ x ∈ xs, f (g x) = x)
    (hGF : ∀ x ∈ xs, g (f x) = x)
    (D : α → Bool) :
    (xs.map f).countP D = xs.countP D := by
  have hNodupMap : (xs.map f).Nodup :=
    nodup_map_of_injOn hNodup fun x hx y hy hxy => by
      have := congrArg g hxy
      rwa [hGF x hx, hGF y hy] at this
  have hPerm : List.Perm (xs.map f) xs := by
    rw [List.perm_ext_iff_of_nodup hNodupMap hNodup]
    intro z
    simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hMem x hx
    · intro hz; exact ⟨g z, hMemG z hz, hFG z hz⟩
  exact hPerm.countP_eq D

/-- Exact modular addition on `Fin p`. -/
def finAdd {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; have := a.isLt; omega))⟩

/-- Exact modular subtraction on `Fin p`. -/
def finSub {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + (p - b.val)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; have := a.isLt; omega))⟩

theorem finAdd_finSub {p : Nat} (a x : Fin p) : finAdd a (finSub x a) = x := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have ha := a.isLt
  have hx := x.isLt
  have h1 : (a.val + (x.val + (p - a.val)) % p) % p = (a.val + (x.val + (p - a.val))) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : a.val + (x.val + (p - a.val)) = x.val + p := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem finSub_finAdd {p : Nat} (a x : Fin p) : finSub (finAdd a x) a = x := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have ha := a.isLt
  have hx := x.isLt
  have h1 : ((a.val + x.val) % p + (p - a.val)) % p = ((a.val + x.val) + (p - a.val)) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : (a.val + x.val) + (p - a.val) = x.val + p := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- **One-Time Pad Theorem on `Fin p`:**
    Translating `List.finRange p` by any fixed `a : Fin p` preserves the exact uniform distribution! -/
theorem exactDistEq_finAdd {p : Nat} (a : Fin p) :
    exactDistEq ((List.finRange p).map (finAdd a)) (List.finRange p) := by
  refine ⟨by simp, fun D => ?_⟩
  exact list_countP_perm_of_bijection (List.finRange p) (finAdd a) (fun x => finSub x a)
    (List.nodup_finRange p)
    (fun _ _ => List.mem_finRange _)
    (fun _ _ => List.mem_finRange _)
    (fun x _ => finAdd_finSub a x)
    (fun x _ => finSub_finAdd a x)
    D

/-- Uniform sample space of all length-`k` vectors `(Fin p)^k` (exact size `p^k`). -/
def uniformVecSpace (p : Nat) : Nat → List (List (Fin p))
  | 0 => [[]]
  | k + 1 => (prodSpace (List.finRange p) (uniformVecSpace p k)).map (fun pair => pair.1 :: pair.2)

theorem uniformVecSpace_length (p k : Nat) :
    (uniformVecSpace p k).length = p ^ k := by
  induction k with
  | zero => simp [uniformVecSpace]
  | succ k ih =>
      simp only [uniformVecSpace, List.length_map, prodSpace_length, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]

/-- Componentwise modular vector addition `v + m` on `List (Fin p)`. -/
def vecMaskFin {p : Nat} : List (Fin p) → List (Fin p) → List (Fin p)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => finAdd a b :: vecMaskFin as bs

theorem exactDistEq_vecMaskFin {p : Nat} (v : List (Fin p)) :
    exactDistEq ((uniformVecSpace p v.length).map (vecMaskFin v)) (uniformVecSpace p v.length) := by
  induction v with
  | nil =>
      simp [uniformVecSpace, vecMaskFin]
      exact exactDistEq_refl [[]]
  | cons a rest ih =>
      refine ⟨by simp [uniformVecSpace], fun D => ?_⟩
      simp only [List.length_cons, uniformVecSpace, List.map_map]
      -- Expand `prodSpace` on both sides via `list_countP_flatMap`
      have hLHS :
          ((prodSpace (List.finRange p) (uniformVecSpace p rest.length)).map
            (vecMaskFin (a :: rest) ∘ fun pair => pair.1 :: pair.2)).countP D
          = ((List.finRange p).map (fun x =>
              ((uniformVecSpace p rest.length).map (fun ms => finAdd a x :: vecMaskFin rest ms)).countP D)).sum := by
        rw [List.countP_map]
        unfold prodSpace
        rw [list_countP_flatMap]
        congr 1
        apply List.map_congr_left
        intro x _
        rw [List.countP_map, List.countP_map]
        rfl
      have hRHS :
          ((prodSpace (List.finRange p) (uniformVecSpace p rest.length)).map
            (fun pair => pair.1 :: pair.2)).countP D
          = ((List.finRange p).map (fun x =>
              ((uniformVecSpace p rest.length).map (fun ms => x :: ms)).countP D)).sum := by
        rw [List.countP_map]
        unfold prodSpace
        rw [list_countP_flatMap]
        congr 1
        apply List.map_congr_left
        intro x _
        rw [List.countP_map, List.countP_map]
        rfl
      rw [hLHS, hRHS]
      have hInner : ∀ x : Fin p,
          ((uniformVecSpace p rest.length).map (fun ms => finAdd a x :: vecMaskFin rest ms)).countP D
          = ((uniformVecSpace p rest.length).map (fun ms => finAdd a x :: ms)).countP D := by
        intro x
        have hStep := (exactDistEq_map (fun ms => finAdd a x :: ms) ih).2 D
        rw [List.map_map] at hStep
        exact hStep
      have hEq1 :
          ((List.finRange p).map (fun x =>
            ((uniformVecSpace p rest.length).map (fun ms => finAdd a x :: vecMaskFin rest ms)).countP D)).sum
          = ((List.finRange p).map (fun x =>
            ((uniformVecSpace p rest.length).map (fun ms => finAdd a x :: ms)).countP D)).sum := by
        congr 1; apply List.map_congr_left; intro x _; exact hInner x
      rw [hEq1]
      have hSwapL :
          ((List.finRange p).map (fun x =>
            ((uniformVecSpace p rest.length).map (fun ms => finAdd a x :: ms)).countP D)).sum
          = ((uniformVecSpace p rest.length).map (fun ms =>
            (((List.finRange p).map (finAdd a)).map (fun y => y :: ms)).countP D)).sum := by
        generalize uniformVecSpace p rest.length = U
        induction U with
        | nil =>
            simp only [List.map_nil, List.countP_nil, List.sum_nil]
            rw [list_sum_replicate_eq, Nat.mul_zero]
        | cons u us ihU =>
            simp only [List.map_cons, List.countP_cons, List.sum_cons]
            have hSplit : ∀ (L : List (Fin p)),
                (L.map (fun x => (if D (finAdd a x :: u) then 1 else 0) +
                  (us.map (fun ms => finAdd a x :: ms)).countP D)).sum
                = (L.map (fun x => if D (finAdd a x :: u) then 1 else 0)).sum +
                  (L.map (fun x => (us.map (fun ms => finAdd a x :: ms)).countP D)).sum := by
              intro L
              induction L with
              | nil => simp
              | cons z zs ihL =>
                  simp only [List.map_cons, List.sum_cons, ihL]
                  omega
            have hRew :
                ((List.finRange p).map (fun x =>
                  (us.map (fun ms => finAdd a x :: ms)).countP D + if D (finAdd a x :: u) then 1 else 0)).sum
                = ((List.finRange p).map (fun x =>
                  (if D (finAdd a x :: u) then 1 else 0) + (us.map (fun ms => finAdd a x :: ms)).countP D)).sum := by
              congr 1; apply List.map_congr_left; intro x _; omega
            rw [hRew, hSplit, ihU]
            have hHead :
                ((List.finRange p).map (fun x => if D (finAdd a x :: u) then 1 else 0)).sum
                = (((List.finRange p).map (finAdd a)).map (fun y => y :: u)).countP D := by
              rw [List.map_map, List.countP_map]
              generalize List.finRange p = L
              induction L with
              | nil => simp
              | cons z zs ihL =>
                  simp only [List.map_cons, List.sum_cons, List.countP_cons, Function.comp_apply, ihL]
                  omega
            rw [hHead]
      have hSwapR :
          ((List.finRange p).map (fun x =>
            ((uniformVecSpace p rest.length).map (fun ms => x :: ms)).countP D)).sum
          = ((uniformVecSpace p rest.length).map (fun ms =>
            ((List.finRange p).map (fun y => y :: ms)).countP D)).sum := by
        generalize uniformVecSpace p rest.length = U
        induction U with
        | nil =>
            simp only [List.map_nil, List.countP_nil, List.sum_nil]
            rw [list_sum_replicate_eq, Nat.mul_zero]
        | cons u us ihU =>
            simp only [List.map_cons, List.countP_cons, List.sum_cons]
            have hSplit : ∀ (L : List (Fin p)),
                (L.map (fun x => (if D (x :: u) then 1 else 0) +
                  (us.map (fun ms => x :: ms)).countP D)).sum
                = (L.map (fun x => if D (x :: u) then 1 else 0)).sum +
                  (L.map (fun x => (us.map (fun ms => x :: ms)).countP D)).sum := by
              intro L
              induction L with
              | nil => simp
              | cons z zs ihL =>
                  simp only [List.map_cons, List.sum_cons, ihL]
                  omega
            have hRew :
                ((List.finRange p).map (fun x =>
                  (us.map (fun ms => x :: ms)).countP D + if D (x :: u) then 1 else 0)).sum
                = ((List.finRange p).map (fun x =>
                  (if D (x :: u) then 1 else 0) + (us.map (fun ms => x :: ms)).countP D)).sum := by
              congr 1; apply List.map_congr_left; intro x _; omega
            rw [hRew, hSplit, ihU]
            have hHead :
                ((List.finRange p).map (fun x => if D (x :: u) then 1 else 0)).sum
                = ((List.finRange p).map (fun y => y :: u)).countP D := by
              rw [List.countP_map]
              generalize List.finRange p = L
              induction L with
              | nil => simp
              | cons z zs ihL =>
                  simp only [List.map_cons, List.sum_cons, List.countP_cons, Function.comp_apply, ihL]
                  omega
            rw [hHead]
      rw [hSwapL, hSwapR]
      congr 1
      apply List.map_congr_left
      intro ms _
      exact (exactDistEq_map (fun y => y :: ms) (exactDistEq_finAdd a)).2 D

/-- **Theorem 1 (Conditional WHIR-STARK HVZK Mask-Oracle Perfect Hiding over `KOALA_P`):**
    Assuming an independent uniform mask vector `ms ∈ (Fin KOALA_P)^k`, masking `k` witness
    evaluations `evals w` produces the exact uniform distribution on `(Fin KOALA_P)^k`. -/
theorem whir_koala_hvzk_mask_perfect_hiding
    {k : Nat} {W : Type} (evals : W → List (Fin KOALA_P))
    (w : W) (hLen : (evals w).length = k) :
    IsPrime KOALA_P ∧
    exactDistEq
      ((uniformVecSpace KOALA_P k).map (fun ms => vecMaskFin (evals w) ms))
      (uniformVecSpace KOALA_P k) := by
  subst hLen
  exact ⟨koala_p_prime, exactDistEq_vecMaskFin (evals w)⟩

/-- **Theorem 2 (Conditional KoalaBear `F_{p^5}` WHIR-STARK HVZK Mask-Oracle Theorem):**
    For `r` extension-field queries (`5 * r` base-field coordinates, exact sample-space cardinality
    `(KOALA_P ^ 5) ^ r`), an independent uniform mask vector produces a perfectly witness-independent
    uniform view. -/
theorem whir_koala_fp5_hvzk_mask_perfect_hiding
    {r : Nat} {W : Type} (evals : W → List (Fin KOALA_P))
    (w : W) (hLen : (evals w).length = 5 * r) :
    exactDistEq
      ((uniformVecSpace KOALA_P (5 * r)).map (fun ms => vecMaskFin (evals w) ms))
      (uniformVecSpace KOALA_P (5 * r)) ∧
    (uniformVecSpace KOALA_P (5 * r)).length = (KOALA_P ^ 5) ^ r := by
  refine ⟨(whir_koala_hvzk_mask_perfect_hiding evals w hLen).2, ?_⟩
  rw [uniformVecSpace_length, ← Nat.pow_mul]

/-- **Theorem 3 (Conditional Full-Rank Linear Mask Pushforward HVZK):**
    Assuming an explicit hypothesis `hFullRank` that a linear blinding map `M` pushes uniform
    randomness onto uniform `(Fin KOALA_P)^k`, adding any witness evaluation `evals w` yields
    a perfectly uniform, witness-independent distribution. -/
theorem whir_full_rank_mask_perfect_hiding
    {k : Nat} {W : Type} (evals : W → List (Fin KOALA_P))
    (w : W) (hLen : (evals w).length = k)
    (M : List (Fin KOALA_P) → List (Fin KOALA_P))
    (hFullRank : exactDistEq ((uniformVecSpace KOALA_P k).map M) (uniformVecSpace KOALA_P k)) :
    exactDistEq
      ((uniformVecSpace KOALA_P k).map (fun r => vecMaskFin (evals w) (M r)))
      (uniformVecSpace KOALA_P k) := by
  have h1 :
      exactDistEq
        (((uniformVecSpace KOALA_P k).map M).map (fun ms => vecMaskFin (evals w) ms))
        ((uniformVecSpace KOALA_P k).map (fun ms => vecMaskFin (evals w) ms)) :=
    exactDistEq_map (fun ms => vecMaskFin (evals w) ms) hFullRank
  rw [List.map_map] at h1
  exact exactDistEq_trans h1 (whir_koala_hvzk_mask_perfect_hiding evals w hLen).2

/-- **Theorem 4 (Cyclic Cancelling LogUp-GKR Blinding Pairs Sum to Zero):**
    In `spartan_whir.rs`, each of the 20 cyclic LogUp-GKR blinding pairs injects `+m / (β - r)`
    and `-m / (β - r)` in adjacent top subtrees. Over any modulus `p > 0`, adding `+(m * dInv)`
    and `+((p - m % p) * dInv)` contributes identically `0 (mod p)`. -/
theorem logup_cyclic_blind_cancels (p m dInv : Nat) (hp : 0 < p) :
    ((m * dInv) + ((p - m % p) * dInv)) % p = 0 := by
  have hlt : m % p < p := Nat.mod_lt m hp
  have hsum : m + (p - m % p) = p * (m / p + 1) := by
    have hdiv := Nat.div_add_mod m p
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [← Nat.add_mul, hsum, Nat.mul_assoc, Nat.mul_mod_right]

end Bip32PqLean.HvzkMask
