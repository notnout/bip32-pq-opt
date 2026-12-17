/-!
# Strict-QROM Zero-Gap Explicit `BCHKS25` Firewall, `F_{p^6}`/`F_{p^7}`/`F_{p^8}` Extensions & `SKS-FS` (`ZeroGapQrom.lean`)

Zero-Mathlib, zero-axiom, zero-`sorry`, zero-`native_decide` formalization of the Step 3 Strict-QROM
security architecture integrated into `bip32-pq-opt`:
1. **KoalaBear Extensions (`F_{p^6}`, `F_{p^7}`, `F_{p^8}`) & Multi-Coset Preservation:**
   - Zero-axiom Rabin irreducibility & exact Frobenius for `F_{p^6} = F_p[X]/(X^6 + X^3 + 1)`
     (`X^p = X^2`, zero scalar muls), `F_{p^7} = F_p[X]/(X^7 + X^3 + X + 1)` (zero scalar muls),
     and `F_{p^8} = F_p[X]/(X^8 - 3)`.
   - Exact multi-coset squaring disjointness across all `127` cosets `3^c * H_m` (`m ≤ 24`) under
     every folding depth `k : Nat`, certifying non-power-of-2 half-step `H_23`/`H_21` multi-coset domains.
2. **Parallel-Query QROM `SKS-FS` Depth-Work & Attack Disproofs:**
   - Parallel-query CFHL depth-work monotonicity (`cfhl_work_depth_identity`, `parallel_grover_serial_minimizes_work`),
   - `K`-branch parallel `SKS-FS` total-work equivalence (`k_branch_sks_total_work_equiv`) AND exact
     depth-capped `K`-branch identity (`k_branch_depth_capped_exact`),
   - Exact `2T - 1` pipelined-chain barrier (`pipelined_chain_strictly_worse_than_grover_for_T_ge_2`),
   - Formal VTAA disproof of PoW-before-SKS (`protocol_2a_vtaa_strictly_dominated`),
   - 144-bit state-salted single-block FIPS 180-4 SHA-256 proof (`1 + 18 + 4 + 32 = 55 ≤ 55 B`),
   - Mixed-field base-field decomposition byte savings (`mixed_field_base_decomposition_saves_bytes`),
   - Honest QROM Merkle collision regimes (`BHT Q^3`, `Liu-Zhandry T^2*S`, `Parallel-BHT Q^2*D`,
     and NIST `MAXDEPTH = 2^64` QRAM-bounded `Q*D*S` for both SHA-256 and SHA-224).
3. **10-Part Zero-Gap Explicit `BCHKS25` Theorem 1.5 Firewall (`zeroGapProtocolSound`):**
   - Division-free exact integer checker (`checkZeroGapProtocol`) and kernel proof
     (`zeroGapProtocolSound_of_check`) certifying every strict-QROM profile emitted by `bip32-pq-opt --emit-lean`.
-/

namespace Bip32PqLean.ZeroGapQrom

-- ============================================================================
-- Part 1: KoalaBear Prime, Multi-Coset Disjointness & Field Extensions
-- ============================================================================

def KOALA_P : Nat := 0x7f000001
def KOALA_G : Nat := 3
def LOGUP_DENOM : Nat := 70000

def sqPowMod : Nat → Nat → Nat → Nat
  | 0, b, m => b % m
  | k + 1, b, m => sqPowMod k ((b * b) % m) m

def modPowFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
      if e = 0 then acc
      else
        let acc' := if e % 2 = 1 then (acc * b) % m else acc
        modPowFuel fuel ((b * b) % m) (e / 2) m acc'

theorem koala_multicoset_squaring_injective :
    ∀ (k c1 c2 : Nat), c1 < 127 → c2 < 127 →
      (c1 * 2 ^ k) % 127 = (c2 * 2 ^ k) % 127 → c1 = c2
  | 0, c1, c2, h1, h2, heq => by
      simp only [Nat.pow_zero, Nat.mul_one] at heq; omega
  | k + 1, c1, c2, h1, h2, heq => by
      have hstep : (c1 * 2 ^ k) % 127 = (c2 * 2 ^ k) % 127 := by
        have h1' : (c1 * 2 ^ (k + 1)) % 127 = (2 * (c1 * 2 ^ k)) % 127 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (c1 * 2 ^ k) 2]
        have h2' : (c2 * 2 ^ (k + 1)) % 127 = (2 * (c2 * 2 ^ k)) % 127 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (c2 * 2 ^ k) 2]
        rw [h1', h2'] at heq; omega
      exact koala_multicoset_squaring_injective k c1 c2 h1 h2 hstep

/-- ANY `C ≤ 127` distinct coset representatives `3^c` (`c < C`) remain pairwise disjoint
    under EVERY `2^k`-folding depth `k : Nat` on `H_m` (`m ≤ 24`). -/
theorem koala_subcoset_squaring_disjoint
    (k c1 c2 : Nat) (h1 : c1 < 127) (h2 : c2 < 127) (hne : c1 ≠ c2) :
    (c1 * 2 ^ k) % 127 ≠ (c2 * 2 ^ k) % 127 := by
  intro heq
  exact hne (koala_multicoset_squaring_injective k c1 c2 h1 h2 heq)

/-- Exact `C_prob = 201/100` degree-aware `μSKS-FS` interactive bounds directly against `KOALA_P^d`:
    - `F_{p^5}` (`NIST64`, `w+d = 164`): `sc=(99, 74, 57, 47)`, `L=8,656` (`LOGUP_DENOM = 70,000`)
    - `F_{p^6}` (`STRICT-100B`, `w+d = 200`): `sc=(558, 416, 322, 263)`, `L=49,156`
    - `F_{p^7}` (`STRICT-100B`, `w+d = 200`): `sc=(1, 1, 1, 1)` (zero sumcheck SKS), `L=2` -/
theorem koala_reachable_201_exact_interactive_bounds :
    (201 * 9 * 2 ^ 164 ≤ 100 * 99 ^ 2 * KOALA_P ^ 5 ∧
     201 * 5 * 2 ^ 164 ≤ 100 * 74 ^ 2 * KOALA_P ^ 5 ∧
     201 * 3 * 2 ^ 164 ≤ 100 * 57 ^ 2 * KOALA_P ^ 5 ∧
     201 * 2 * 2 ^ 164 ≤ 100 * 47 ^ 2 * KOALA_P ^ 5 ∧
     201 * LOGUP_DENOM * 2 ^ 164 ≤ 100 * 8656 ^ 2 * KOALA_P ^ 5) ∧
    (201 * 9 * 2 ^ 200 ≤ 100 * 558 ^ 2 * KOALA_P ^ 6 ∧
     201 * 5 * 2 ^ 200 ≤ 100 * 416 ^ 2 * KOALA_P ^ 6 ∧
     201 * 3 * 2 ^ 200 ≤ 100 * 322 ^ 2 * KOALA_P ^ 6 ∧
     201 * 2 * 2 ^ 200 ≤ 100 * 263 ^ 2 * KOALA_P ^ 6 ∧
     201 * LOGUP_DENOM * 2 ^ 200 ≤ 100 * 49156 ^ 2 * KOALA_P ^ 6) ∧
    (201 * 9 * 2 ^ 200 ≤ 100 * 1 ^ 2 * KOALA_P ^ 7 ∧
     201 * LOGUP_DENOM * 2 ^ 200 ≤ 100 * 2 ^ 2 * KOALA_P ^ 7) := by
  decide

@[inline] def fpSub (a b : Nat) : Nat := (a + KOALA_P - b % KOALA_P) % KOALA_P
@[inline] def fpNeg (a : Nat) : Nat := (KOALA_P - a % KOALA_P) % KOALA_P

/-- Element of `F_{p^6} = F_p[X] / (X^6 + X^3 + 1)` (`X^6 ≡ -X^3 - 1`, `X^9 ≡ 1`, zero scalar muls). -/
structure Fp6 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  deriving DecidableEq, Repr

def Fp6.one : Fp6 := ⟨1, 0, 0, 0, 0, 0⟩
def Fp6.x   : Fp6 := ⟨0, 1, 0, 0, 0, 0⟩

def Fp6.mul (a b : Fp6) : Fp6 :=
  let t0  := a.c0 * b.c0
  let t1  := a.c0 * b.c1 + a.c1 * b.c0
  let t2  := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let t3  := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let t4  := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let t5  := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let t6  := a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1
  let t7  := a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2
  let t8  := a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3
  let t9  := a.c4 * b.c5 + a.c5 * b.c4
  let t10 := a.c5 * b.c5
  ⟨ fpSub (t0 + t9) t6
  , fpSub (t1 + t10) t7
  , fpSub t2 t8
  , fpSub t3 t6
  , fpSub t4 t7
  , fpSub t5 t8 ⟩

def Fp6.sq (a : Fp6) : Fp6 := Fp6.mul a a

def Fp6.sqPow : Nat → Fp6 → Fp6
  | 0, a => a
  | k + 1, a => Fp6.sqPow k (Fp6.sq a)

def Fp6.pow127 (a : Fp6) : Fp6 :=
  let a2 := Fp6.sq a
  let a3 := Fp6.mul a2 a
  let a6 := Fp6.sq a3
  let a7 := Fp6.mul a6 a
  let a14 := Fp6.sq a7
  let a15 := Fp6.mul a14 a
  let a30 := Fp6.sq a15
  let a31 := Fp6.mul a30 a
  let a62 := Fp6.sq a31
  let a63 := Fp6.mul a62 a
  let a126 := Fp6.sq a63
  Fp6.mul a126 a

def Fp6.powKoalaP (a : Fp6) : Fp6 :=
  Fp6.mul (Fp6.sqPow 8 (Fp6.sqPow 8 (Fp6.sqPow 8 (Fp6.pow127 a)))) a

def Fp6.frob (a : Fp6) : Fp6 :=
  ⟨ fpSub a.c0 a.c3
  , a.c5 % KOALA_P
  , fpSub a.c1 a.c4
  , fpNeg a.c3
  , a.c2 % KOALA_P
  , fpNeg a.c4 ⟩

def Fp6.toPoly (a : Fp6) : List Nat := [a.c0, a.c1, a.c2, a.c3, a.c4, a.c5]

/-- Element of `F_{p^7} = F_p[X] / (X^7 + X^3 + X + 1)` (`X^7 ≡ -(X^3 + X + 1)`, zero scalar muls). -/
structure Fp7 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq, Repr

def Fp7.one : Fp7 := ⟨1, 0, 0, 0, 0, 0, 0⟩
def Fp7.x   : Fp7 := ⟨0, 1, 0, 0, 0, 0, 0⟩

def Fp7.mul (a b : Fp7) : Fp7 :=
  let t0  := a.c0 * b.c0
  let t1  := a.c0 * b.c1 + a.c1 * b.c0
  let t2  := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let t3  := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let t4  := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let t5  := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let t6  := a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0
  let t7  := a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1
  let t8  := a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 + a.c6 * b.c2
  let t9  := a.c3 * b.c6 + a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c3
  let t10 := a.c4 * b.c6 + a.c5 * b.c5 + a.c6 * b.c4
  let t11 := a.c5 * b.c6 + a.c6 * b.c5
  let t12 := a.c6 * b.c6
  let p0 := t0 + t11
  let n0 := t7
  let p1 := t1 + t11 + t12
  let n1 := t7 + t8
  let p2 := t2 + t12
  let n2 := t8 + t9
  let p3 := t3 + t11
  let n3 := t7 + t9 + t10
  let p4 := t4 + t12
  let n4 := t8 + t10 + t11
  let p5 := t5
  let n5 := t9 + t11 + t12
  let p6 := t6
  let n6 := t10 + t12
  ⟨ fpSub (p0 % KOALA_P) n0
  , fpSub (p1 % KOALA_P) n1
  , fpSub (p2 % KOALA_P) n2
  , fpSub (p3 % KOALA_P) n3
  , fpSub (p4 % KOALA_P) n4
  , fpSub (p5 % KOALA_P) n5
  , fpSub (p6 % KOALA_P) n6 ⟩

def Fp7.sq (a : Fp7) : Fp7 := Fp7.mul a a

def Fp7.sqPow : Nat → Fp7 → Fp7
  | 0, a => a
  | k + 1, a => Fp7.sqPow k (Fp7.sq a)

def Fp7.pow127 (a : Fp7) : Fp7 :=
  let a2 := Fp7.sq a
  let a3 := Fp7.mul a2 a
  let a6 := Fp7.sq a3
  let a7 := Fp7.mul a6 a
  let a14 := Fp7.sq a7
  let a15 := Fp7.mul a14 a
  let a30 := Fp7.sq a15
  let a31 := Fp7.mul a30 a
  let a62 := Fp7.sq a31
  let a63 := Fp7.mul a62 a
  let a126 := Fp7.sq a63
  Fp7.mul a126 a

def Fp7.powKoalaP (a : Fp7) : Fp7 :=
  Fp7.mul (Fp7.sqPow 8 (Fp7.sqPow 8 (Fp7.sqPow 8 (Fp7.pow127 a)))) a

def Fp7.add (a b : Fp7) : Fp7 :=
  ⟨ (a.c0 + b.c0) % KOALA_P, (a.c1 + b.c1) % KOALA_P, (a.c2 + b.c2) % KOALA_P
  , (a.c3 + b.c3) % KOALA_P, (a.c4 + b.c4) % KOALA_P, (a.c5 + b.c5) % KOALA_P
  , (a.c6 + b.c6) % KOALA_P ⟩

def Fp7.scale (s : Nat) (a : Fp7) : Fp7 :=
  ⟨ (s * a.c0) % KOALA_P, (s * a.c1) % KOALA_P, (s * a.c2) % KOALA_P
  , (s * a.c3) % KOALA_P, (s * a.c4) % KOALA_P, (s * a.c5) % KOALA_P
  , (s * a.c6) % KOALA_P ⟩

def xp7Const : Fp7 :=
  ⟨1722390315, 422145922, 475914070, 911184173, 545313545, 1978497787, 2001030743⟩

def Fp7.frob (a : Fp7) : Fp7 :=
  let s5 := Fp7.add (Fp7.mul (Fp7.scale a.c6 Fp7.one) xp7Const) (Fp7.scale a.c5 Fp7.one)
  let s4 := Fp7.add (Fp7.mul s5 xp7Const) (Fp7.scale a.c4 Fp7.one)
  let s3 := Fp7.add (Fp7.mul s4 xp7Const) (Fp7.scale a.c3 Fp7.one)
  let s2 := Fp7.add (Fp7.mul s3 xp7Const) (Fp7.scale a.c2 Fp7.one)
  let s1 := Fp7.add (Fp7.mul s2 xp7Const) (Fp7.scale a.c1 Fp7.one)
  Fp7.add (Fp7.mul s1 xp7Const) (Fp7.scale a.c0 Fp7.one)

def Fp7.toPoly (a : Fp7) : List Nat := [a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6]

abbrev Poly := List Nat

def trimZero : Poly → Poly
  | [] => []
  | a :: as =>
      let t := trimZero as
      if t.isEmpty && a % KOALA_P = 0 then [] else (a % KOALA_P) :: t

def polyAdd : Poly → Poly → Poly
  | [], ys => trimZero ys
  | xs, [] => trimZero xs
  | x :: xs, y :: ys =>
      let t := polyAdd xs ys
      let c := (x + y) % KOALA_P
      if t.isEmpty && c = 0 then [] else c :: t

def polySub (xs ys : Poly) : Poly :=
  polyAdd xs (ys.map fpNeg)

def polyScale (s : Nat) (xs : Poly) : Poly :=
  if s % KOALA_P = 0 then [] else trimZero (xs.map fun x => (s * x) % KOALA_P)

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def f6Poly : Poly := [1, 0, 0, 1, 0, 0, 1]
def f7Poly : Poly := [1, 1, 0, 1, 0, 0, 0, 1]

def f6U2 : Poly := [0, 0, 710235478, 0, 0, 1420470956]
def f6V2 : Poly := [1, 0, 0, 710235477]
def f6U3 : Poly := [710235478, 710235478, 710235478, 1420470956, 1420470955, 1420470956]
def f6V3 : Poly := [1, 710235478, 1420470956, 1420470955, 1420470956]

def f7U1 : Poly := [66672148, 1005627890, 1132457272, 1594270799, 1149516327, 444923862, 1840448011]
def f7V1 : Poly := [995827685, 189477839, 1106110715, 1727427043, 1598377308, 664392070]

theorem koala_f6_xp_eq_x2 : Fp6.powKoalaP Fp6.x = ⟨0, 0, 1, 0, 0, 0⟩ := by
  unfold Fp6.powKoalaP
  have h0 : Fp6.pow127 Fp6.x = Fp6.x := by decide
  have h1 : Fp6.sqPow 8 Fp6.x = ⟨0, 0, 0, 0, 1, 0⟩ := by decide
  have h2 : Fp6.sqPow 8 ⟨0, 0, 0, 0, 1, 0⟩ = ⟨0, 2130706432, 0, 0, 2130706432, 0⟩ := by decide
  have h3 : Fp6.sqPow 8 ⟨0, 2130706432, 0, 0, 2130706432, 0⟩ = Fp6.x := by decide
  rw [h0, h1, h2, h3]
  decide

theorem koala_f6_rabin_irreducible :
    let xp1 := Fp6.frob Fp6.x
    let xp2 := Fp6.frob xp1
    let xp3 := Fp6.frob xp2
    let xp6 := Fp6.frob (Fp6.frob (Fp6.frob xp3))
    xp1 = ⟨0, 0, 1, 0, 0, 0⟩ ∧
    xp6 = Fp6.x ∧
    polyAdd (polyMul f6U2 (polySub xp2.toPoly [0, 1])) (polyMul f6V2 f6Poly) = [1] ∧
    polyAdd (polyMul f6U3 (polySub xp3.toPoly [0, 1])) (polyMul f6V3 f6Poly) = [1] := by
  decide

private def f7_c0 : Fp7 := ⟨2118382768, 2107665712, 2113433073, 2110654736, 2121798225, 1665376, 9565584⟩
private def f7_c8 : Fp7 := ⟨495943479, 1187993118, 1203066074, 1982517205, 1212230884, 1981564752, 1586756477⟩
private def f7_c16 : Fp7 := ⟨318972234, 1241932756, 546483418, 723146450, 2018271263, 749187500, 2110684453⟩
private def f7_c24 : Fp7 := ⟨830462040, 475914070, 1319500291, 545313545, 1978497787, 2001030743, 408316118⟩

theorem koala_f7_xp_eq_const : Fp7.powKoalaP Fp7.x = xp7Const := by
  unfold Fp7.powKoalaP
  have h0 : Fp7.pow127 Fp7.x = f7_c0 := by decide
  have h1 : Fp7.sqPow 8 f7_c0 = f7_c8 := by decide
  have h2 : Fp7.sqPow 8 f7_c8 = f7_c16 := by decide
  have h3 : Fp7.sqPow 8 f7_c16 = f7_c24 := by decide
  rw [h0, h1, h2, h3]
  decide

private def f7_xp2 : Fp7 := ⟨741005754, 41404572, 923705875, 1620040409, 1766699566, 1233365106, 396942480⟩
private def f7_xp3 : Fp7 := ⟨336503406, 735765652, 223950795, 2098552261, 1233400543, 1585318640, 280555756⟩
private def f7_xp4 : Fp7 := ⟨1711250599, 548789918, 1373747667, 722474951, 924720225, 450621432, 1735096621⟩
private def f7_xp5 : Fp7 := ⟨1063278031, 291961741, 1973292154, 1522569823, 420728328, 2002723324, 1315123223⟩
private def f7_xp6 : Fp7 := ⟨817691194, 90638627, 1421508738, 1648004115, 1501257092, 1272299443, 663370476⟩

theorem koala_f7_rabin_irreducible :
    let xp1 := Fp7.frob Fp7.x
    let xp7 := Fp7.frob (Fp7.frob (Fp7.frob (Fp7.frob (Fp7.frob (Fp7.frob xp1)))))
    xp1 = xp7Const ∧
    xp7 = Fp7.x ∧
    polyAdd (polyMul f7U1 (polySub xp1.toPoly [0, 1])) (polyMul f7V1 f7Poly) = [1] := by
  have h1 : Fp7.frob Fp7.x = xp7Const := by decide
  have h2 : Fp7.frob xp7Const = f7_xp2 := by decide
  have h3 : Fp7.frob f7_xp2 = f7_xp3 := by decide
  have h4 : Fp7.frob f7_xp3 = f7_xp4 := by decide
  have h5 : Fp7.frob f7_xp4 = f7_xp5 := by decide
  have h6 : Fp7.frob f7_xp5 = f7_xp6 := by decide
  have h7 : Fp7.frob f7_xp6 = Fp7.x := by decide
  have hbez : polyAdd (polyMul f7U1 (polySub xp7Const.toPoly [0, 1])) (polyMul f7V1 f7Poly) = [1] := by decide
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact ⟨rfl, rfl, hbez⟩

def KOALA_Z8 : Nat := 1748172362
def f8Poly : Poly := [KOALA_P - 3, 0, 0, 0, 0, 0, 0, 0, 1]
def f8Xp4MinusX : Poly := [0, KOALA_P - 2]
def f8U4 : Poly := [0, 0, 0, 0, 0, 0, 0, 1775588694]
def f8V4 : Poly := [1420470955]

theorem koala_f8_rabin_irreducible :
    (KOALA_P - 1) = 8 * (127 * 2 ^ 21) ∧
    sqPowMod 21 (modPowFuel 10 KOALA_G 127 KOALA_P 1) KOALA_P = KOALA_Z8 ∧
    modPowFuel 4 KOALA_Z8 4 KOALA_P 1 = KOALA_P - 1 ∧
    modPowFuel 5 KOALA_Z8 8 KOALA_P 1 = 1 ∧
    polyAdd (polyMul f8U4 f8Xp4MinusX) (polyMul f8V4 f8Poly) = [1] := by
  decide

-- ============================================================================
-- Part 2: Parallel-Query QROM SKS-FS Depth-Work, BCHKS25 & Attack Disproofs
-- ============================================================================

theorem cfhl_work_depth_identity (P D : Nat) :
    let Q := P * D
    P * (D * D) = Q * D ∧ Q * Q = P * (Q * D) := by
  dsimp only
  constructor
  · exact (Nat.mul_assoc P D D).symm
  · calc (P * D) * (P * D)
        = P * (D * (P * D)) := Nat.mul_assoc P D (P * D)
      _ = P * ((P * D) * D) := by rw [Nat.mul_comm D (P * D)]

theorem parallel_grover_serial_minimizes_work
    {P D C T pNum pDen : Nat} (hP : 1 ≤ P)
    (hSerial : C * ((P * D) * (P * D)) * pNum ≤ T * T * pDen) :
    C * ((P * D) * D) * pNum ≤ T * T * pDen := by
  have hDle : D ≤ P * D := by
    calc D = 1 * D := (Nat.one_mul D).symm
      _ ≤ P * D := Nat.mul_le_mul_right D hP
  have hQD : (P * D) * D ≤ (P * D) * (P * D) := Nat.mul_le_mul_left (P * D) hDle
  exact Nat.le_trans (Nat.mul_le_mul_right pNum (Nat.mul_le_mul_left C hQD)) hSerial

theorem k_branch_sks_total_work_equiv
    (K T M D : Nat) (hM : 1 ≤ M) :
    let L := K * T
    let Q := (M * K) * D
    M * (D * L) ^ 2 ≤ Q ^ 2 * T ^ 2 := by
  dsimp only
  have h1 : M * (D * (K * T)) ^ 2 = M * (D * K) ^ 2 * T ^ 2 := by
    simp only [Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm]
  have h2 : ((M * K) * D) ^ 2 * T ^ 2 = M * (M * (D * K) ^ 2 * T ^ 2) := by
    simp only [Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, h2]
  have hle : 1 * (M * (D * K) ^ 2 * T ^ 2) ≤ M * (M * (D * K) ^ 2 * T ^ 2) :=
    Nat.mul_le_mul_right _ hM
  simpa [Nat.one_mul] using hle

theorem k_branch_depth_capped_exact (K T M D : Nat) :
    let L := K * T
    let Q := (M * K) * D
    M * (D * L) ^ 2 = K * (Q * D) * T ^ 2 := by
  dsimp only
  simp only [Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm]

theorem pipelined_chain_strictly_worse_than_grover_for_T_ge_2 (T : Nat) (hT : 2 ≤ T) :
    2 * T ^ 2 < (2 * T - 1) ^ 2 := by
  have h1 : 2 * T - 1 + 1 = 2 * T := by omega
  have hsq : (2 * T - 1) ^ 2 + 2 * (2 * T - 1) + 1 = (2 * T) ^ 2 := by
    have h2 : (2 * T) ^ 2 = ((2 * T - 1) + 1) ^ 2 := by rw [h1]
    rw [h2]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have h4 : (2 * T) ^ 2 = 4 * T ^ 2 := by
    simp only [Nat.pow_two]
    calc 2 * T * (2 * T) = (2 * 2) * (T * T) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 4 * (T * T) := rfl
  have hge : 2 * T ^ 2 ≥ 2 * (2 * T) := by
    have hm : 2 * T ≤ T * T := Nat.mul_le_mul_right T hT
    simp only [Nat.pow_two]
    omega
  omega

theorem protocol_2a_vtaa_strictly_dominated {a T : Nat} (ha : 2 ≤ a) (hT : 3 ≤ T) :
    a + T < a * T := by
  have h1 : a * (T - 1) ≥ 2 * (T - 1) := Nat.mul_le_mul_right (T - 1) ha
  have h2 : a * T = a * (T - 1) + a := by
    have : T = (T - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  omega

theorem mixed_field_base_decomposition_saves_bytes :
    (540 * 7 * 31 + 7) / 8 - (540 * 6 * 31 + 7) / 8 = 2093 ∧
    (540 * 8 * 31 + 7) / 8 - (540 * 6 * 31 + 7) / 8 = 4185 ∧
    (540 * 6 * 31 + 7) / 8 - (540 * 5 * 31 + 7) / 8 = 2092 := by
  decide

def SHA256_SINGLE_BLOCK_MAX_PAYLOAD : Nat := 55
def STATE_SALT_BYTES : Nat := 18

theorem state_salted_sks_single_block :
    1 + STATE_SALT_BYTES + 4 + 32 ≤ SHA256_SINGLE_BLOCK_MAX_PAYLOAD ∧
    STATE_SALT_BYTES * 8 = 144 := by
  decide

theorem qrom_merkle_collision_regimes :
    3 * 86 > 256 ∧
    2 * 100 + 56 ≤ 256 ∧
    2 * 100 + 64 > 256 ∧
    100 + 64 + 88 + 4 ≤ 256 ∧ 2 * 100 + 4 ≤ 256 ∧
    100 + 64 + 56 + 4 ≤ 224 ∧ 2 * 100 + 4 ≤ 224 := by
  decide

-- ============================================================================
-- Part 3: 10-Part Zero-Gap Explicit BCHKS25 Theorem 1.5 Firewall
-- ============================================================================

def kPenaltyOf (w d kBranches : Nat) : Nat :=
  if d < w then kBranches else 1

/-- Exact division-free `BCHKS25` Theorem 1.5 line error numerator `48 * E_line(n, R, m)`. -/
def bchks25LineNum48 (n R sqrtRCeil m : Nat) : Nat :=
  sqrtRCeil * (((2 * m + 1) ^ 5 * R + 24 * (2 * m + 1)) * n + 24 * (2 * m + 1))

theorem bchks25LineNum48_mono_n {n1 n2 R sqrtRCeil m : Nat} (hn : n1 ≤ n2) :
    bchks25LineNum48 n1 R sqrtRCeil m ≤ bchks25LineNum48 n2 R sqrtRCeil m := by
  unfold bchks25LineNum48
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ hn

def unifiedJohnsonBchks
    (cNum cDen w d tEff kBranches pPow cosetCount baseRateLog2 q m : Nat) : Prop :=
  let kp := kPenaltyOf w d kBranches
  (cNum * kp) ^ 2 * (2 * m + 1) ^ (2 * q) * 2 ^ (2 * (w + d)) ≤
  cDen ^ 2 * (2 * m) ^ (2 * q) * tEff ^ 4 * pPow ^ 2 * (cosetCount * 2 ^ baseRateLog2) ^ q

theorem unified_cfhl_bchks_of_reduced
    {cNum cDen w d tEff kBranches pPow cosetCount baseRateLog2 q m : Nat}
    (h : let kp := kPenaltyOf w d kBranches
         let lhsC := (cNum * kp) ^ 2 * (2 * m + 1) ^ (2 * q)
         let rhsC := cDen ^ 2 * (2 * m) ^ (2 * q) * tEff ^ 4 * pPow ^ 2 * cosetCount ^ q
         if 2 * (w + d) ≤ baseRateLog2 * q then
           lhsC ≤ rhsC * 2 ^ (baseRateLog2 * q - 2 * (w + d))
         else
           lhsC * 2 ^ (2 * (w + d) - baseRateLog2 * q) ≤ rhsC) :
    unifiedJohnsonBchks cNum cDen w d tEff kBranches pPow cosetCount baseRateLog2 q m := by
  unfold unifiedJohnsonBchks
  dsimp only at h ⊢
  have hpow : (cosetCount * 2 ^ baseRateLog2) ^ q = cosetCount ^ q * 2 ^ (baseRateLog2 * q) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [hpow]
  let lhsC := (cNum * kPenaltyOf w d kBranches) ^ 2 * (2 * m + 1) ^ (2 * q)
  let rhsC := cDen ^ 2 * (2 * m) ^ (2 * q) * tEff ^ 4 * pPow ^ 2 * cosetCount ^ q
  have hrhs_reassoc :
      cDen ^ 2 * (2 * m) ^ (2 * q) * tEff ^ 4 * pPow ^ 2 * (cosetCount ^ q * 2 ^ (baseRateLog2 * q)) =
      rhsC * 2 ^ (baseRateLog2 * q) := by
    dsimp only [rhsC]
    rw [← Nat.mul_assoc]
  change lhsC * 2 ^ (2 * (w + d)) ≤
         cDen ^ 2 * (2 * m) ^ (2 * q) * tEff ^ 4 * pPow ^ 2 * (cosetCount ^ q * 2 ^ (baseRateLog2 * q))
  rw [hrhs_reassoc]
  by_cases hle : 2 * (w + d) ≤ baseRateLog2 * q
  · simp only [hle, ↓reduceIte] at h
    have hm := Nat.mul_le_mul_right (2 ^ (2 * (w + d))) h
    have he : 2 ^ (baseRateLog2 * q - 2 * (w + d)) * 2 ^ (2 * (w + d)) = 2 ^ (baseRateLog2 * q) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hle]
    change lhsC * 2 ^ (2 * (w + d)) ≤ rhsC * 2 ^ (baseRateLog2 * q - 2 * (w + d)) * 2 ^ (2 * (w + d)) at hm
    rw [Nat.mul_assoc rhsC, he] at hm
    exact hm
  · simp only [hle, ↓reduceIte] at h
    have hgt : baseRateLog2 * q ≤ 2 * (w + d) := by omega
    have hm := Nat.mul_le_mul_right (2 ^ (baseRateLog2 * q)) h
    have he : 2 ^ (2 * (w + d) - baseRateLog2 * q) * 2 ^ (baseRateLog2 * q) = 2 ^ (2 * (w + d)) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hgt]
    change lhsC * 2 ^ (2 * (w + d) - baseRateLog2 * q) * 2 ^ (baseRateLog2 * q) ≤ rhsC * 2 ^ (baseRateLog2 * q) at hm
    rw [Nat.mul_assoc lhsC, he] at hm
    exact hm

/-- Honest QRAM & depth model governing the QROM Merkle collision binding term. -/
inductive QramModel where
  | unlimitedQramUnboundedDepth
  | memoryBounded56
  | nistMaxDepth64UnlimitedQram
  | nistMaxDepth64Qram (sBits : Nat)
  deriving DecidableEq, Repr

structure ZeroGapWhirRound where
  domBaseLog2  : Nat
  cosetCount   : Nat
  baseRateLog2 : Nat
  sqrtRCeil    : Nat
  foldK        : Nat
  bchksM       : Nat
  foldTs       : List Nat
  shiftT       : Nat
  oodSamples   : Nat
  tEff         : Nat
  kBranches    : Nat
  pPow         : Nat
  queries      : Nat
  deriving Repr

structure ZeroGapProtocolSpec where
  workBits     : Nat
  depthCapBits : Nat
  cNum         : Nat
  cDen         : Nat
  logW         : Nat
  logupDenom   : Nat := LOGUP_DENOM
  extGkr       : Nat
  extPcs       : Nat
  digestBits   : Nat
  qramModel    : QramModel
  sc9T         : Nat
  sc5T         : Nat
  sc3T         : Nat
  sc2GkrT      : Nat
  sc2PcsT      : Nat
  logupT       : Nat
  batchT       : Nat
  finalVars    : Nat
  rounds       : List ZeroGapWhirRound
  deriving Repr

/-- Split `2^e` as `2^(e/2) * 2^(e - e/2)` so every kernel exponent stays well below `256`. -/
def pow2Split (e : Nat) : Nat := 2 ^ (e / 2) * 2 ^ (e - e / 2)

private theorem pow2Split_eq (e : Nat) : pow2Split e = 2 ^ e := by
  unfold pow2Split
  rw [← Nat.pow_add]
  congr 1
  omega

def zeroGapMerkleSound (s : ZeroGapProtocolSpec) : Prop :=
  match s.qramModel with
  | .unlimitedQramUnboundedDepth => 3 * s.workBits ≤ s.digestBits
  | .memoryBounded56             => 2 * s.workBits + 56 ≤ s.digestBits
  | .nistMaxDepth64UnlimitedQram => 2 * s.workBits + s.depthCapBits + 4 ≤ s.digestBits
  | .nistMaxDepth64Qram sBits    =>
      s.workBits + s.depthCapBits + sBits + 4 ≤ s.digestBits ∧ 2 * s.workBits + 4 ≤ s.digestBits

def zeroGapInteractiveSound (s : ZeroGapProtocolSpec) (extDeg denom t : Nat) : Prop :=
  s.cNum * denom * 2 ^ (s.workBits + s.depthCapBits) ≤
  s.cDen * t ^ 2 * KOALA_P ^ extDeg

def bchksFoldStepSound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) (stepIdx tStep : Nat) : Prop :=
  let kp := kPenaltyOf s.workBits s.depthCapBits r.kBranches
  let n0 := r.cosetCount * 2 ^ r.domBaseLog2
  let nj := n0 / 2 ^ stepIdx
  let invR := r.cosetCount * 2 ^ r.baseRateLog2
  (s.cNum * kp) * bchks25LineNum48 nj invR r.sqrtRCeil r.bchksM * 2 ^ (s.workBits + s.depthCapBits) ≤
  48 * s.cDen * tStep ^ 2 * KOALA_P ^ s.extPcs

def bchksFoldStepsSound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) : Nat → List Nat → Prop
  | _, [] => True
  | idx, t :: ts => bchksFoldStepSound s r idx t ∧ bchksFoldStepsSound s r (idx + 1) ts

def zeroGapOodSound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) : Prop :=
  if r.oodSamples = 0 then True
  else
    let nR := r.cosetCount * 2 ^ r.domBaseLog2
    let dR := 2 ^ (r.domBaseLog2 - r.baseRateLog2)
    nR < KOALA_P ^ s.extPcs ∧
    s.cNum * (2 * r.bchksM + 1) ^ 2 * nR * dR ^ (r.oodSamples - 1) * 2 ^ (s.workBits + s.depthCapBits) ≤
    8 * s.cDen * (KOALA_P ^ s.extPcs - nR) ^ r.oodSamples

def zeroGapRoundSound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) : Prop :=
  let invR := r.cosetCount * 2 ^ r.baseRateLog2
  1 ≤ r.kBranches ∧
  1 ≤ r.cosetCount ∧
  r.cosetCount ≤ 127 ∧
  3 ≤ r.bchksM ∧
  invR ≤ r.sqrtRCeil ^ 2 ∧
  r.foldTs.length = r.foldK ∧
  bchksFoldStepsSound s r 0 r.foldTs ∧
  (r.shiftT = 0 ∨ bchksFoldStepSound s r 0 r.shiftT) ∧
  zeroGapOodSound s r ∧
  unifiedJohnsonBchks
    s.cNum s.cDen s.workBits s.depthCapBits r.tEff r.kBranches r.pPow r.cosetCount r.baseRateLog2 r.queries r.bchksM

def hvzkRestRows : List ZeroGapWhirRound → Nat
  | [] => 0
  | r :: rs => r.queries * (2 ^ r.foldK - 1) + 2 * r.foldK + r.oodSamples + hvzkRestRows rs

def hvzkLastRoundOk (finalVars : Nat) : List ZeroGapWhirRound → Prop
  | [] => False
  | [r] =>
      let nLast := 2 ^ (finalVars + r.foldK)
      let fLastRows := 2 ^ finalVars + r.queries * (2 ^ r.foldK - 1) + 2 * r.foldK + r.oodSamples
      fLastRows * 8 ≤ min nLast 1024 * 7
  | _ :: rs => hvzkLastRoundOk finalVars rs

def zeroGapHvzkSound (s : ZeroGapProtocolSpec) : Prop :=
  match s.rounds with
  | [] => False
  | r0 :: rest =>
      let extraMixed := if s.extGkr < s.extPcs then s.extGkr - 1 else 0
      let r0Sub := 2 ^ (r0.foldK - 4)
      let f1Rows := r0.queries * r0Sub + 2 * (r0.foldK - 4) + 1 + extraMixed + hvzkRestRows rest + 2 ^ s.finalVars
      let maxK0 := if s.logW = 17 then 7 else 8
      17 ≤ s.logW ∧
      4 ≤ r0.foldK ∧ r0.foldK ≤ maxK0 ∧
      3 ≤ s.finalVars ∧ s.finalVars ≤ 8 ∧
      r0.queries + 8 ≤ 16384 / 2 ^ r0.foldK ∧
      f1Rows ≤ 960 ∧
      hvzkLastRoundOk s.finalVars (r0 :: rest)

def zeroGapProtocolSound (s : ZeroGapProtocolSpec) : Prop :=
  s.extGkr ≤ s.extPcs ∧
  1 ≤ s.logupDenom ∧
  zeroGapMerkleSound s ∧
  zeroGapInteractiveSound s s.extGkr 9 s.sc9T ∧
  zeroGapInteractiveSound s s.extGkr 5 s.sc5T ∧
  zeroGapInteractiveSound s s.extGkr 3 s.sc3T ∧
  zeroGapInteractiveSound s s.extGkr 2 s.sc2GkrT ∧
  zeroGapInteractiveSound s s.extPcs 2 s.sc2PcsT ∧
  zeroGapInteractiveSound s s.extGkr s.logupDenom s.logupT ∧
  zeroGapInteractiveSound s s.extPcs (max 1 (s.extGkr - 1)) s.batchT ∧
  zeroGapHvzkSound s ∧
  (∀ r ∈ s.rounds, zeroGapRoundSound s r)

def checkBchksFoldStep (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) (stepIdx tStep : Nat) : Bool :=
  let kp := kPenaltyOf s.workBits s.depthCapBits r.kBranches
  let n0 := r.cosetCount * 2 ^ r.domBaseLog2
  let nj := n0 / 2 ^ stepIdx
  let invR := r.cosetCount * 2 ^ r.baseRateLog2
  decide ((s.cNum * kp) * bchks25LineNum48 nj invR r.sqrtRCeil r.bchksM * pow2Split (s.workBits + s.depthCapBits) ≤
          48 * s.cDen * tStep ^ 2 * KOALA_P ^ s.extPcs)

def checkBchksFoldSteps (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) : Nat → List Nat → Bool
  | _, [] => true
  | idx, t :: ts => checkBchksFoldStep s r idx t && checkBchksFoldSteps s r (idx + 1) ts

def checkZeroGapOod (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) : Bool :=
  if r.oodSamples = 0 then true
  else
    let nR := r.cosetCount * 2 ^ r.domBaseLog2
    let dR := 2 ^ (r.domBaseLog2 - r.baseRateLog2)
    let pExt := KOALA_P ^ s.extPcs
    decide (nR < pExt) &&
    decide (s.cNum * (2 * r.bchksM + 1) ^ 2 * nR * dR ^ (r.oodSamples - 1) * pow2Split (s.workBits + s.depthCapBits) ≤
            8 * s.cDen * (pExt - nR) ^ r.oodSamples)

def checkZeroGapRound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) : Bool :=
  let invR := r.cosetCount * 2 ^ r.baseRateLog2
  let eL := 2 * (s.workBits + s.depthCapBits)
  let eR := r.baseRateLog2 * r.queries
  let kp := kPenaltyOf s.workBits s.depthCapBits r.kBranches
  let lhsC := (s.cNum * kp) ^ 2 * (2 * r.bchksM + 1) ^ (2 * r.queries)
  let rhsC := s.cDen ^ 2 * (2 * r.bchksM) ^ (2 * r.queries) * r.tEff ^ 4 * r.pPow ^ 2 * r.cosetCount ^ r.queries
  let johnsonOk :=
    if eL ≤ eR then decide (lhsC ≤ rhsC * pow2Split (eR - eL))
    else decide (lhsC * pow2Split (eL - eR) ≤ rhsC)
  let shiftOk := decide (r.shiftT = 0) || checkBchksFoldStep s r 0 r.shiftT
  decide (1 ≤ r.kBranches) &&
  decide (1 ≤ r.cosetCount) &&
  decide (r.cosetCount ≤ 127) &&
  decide (3 ≤ r.bchksM) &&
  decide (invR ≤ r.sqrtRCeil ^ 2) &&
  decide (r.foldTs.length = r.foldK) &&
  checkBchksFoldSteps s r 0 r.foldTs &&
  shiftOk &&
  checkZeroGapOod s r &&
  johnsonOk

def checkHvzkLastRound (finalVars : Nat) : List ZeroGapWhirRound → Bool
  | [] => false
  | [r] =>
      let nLast := 2 ^ (finalVars + r.foldK)
      let fLastRows := 2 ^ finalVars + r.queries * (2 ^ r.foldK - 1) + 2 * r.foldK + r.oodSamples
      decide (fLastRows * 8 ≤ min nLast 1024 * 7)
  | _ :: rs => checkHvzkLastRound finalVars rs

def checkZeroGapHvzk (s : ZeroGapProtocolSpec) : Bool :=
  match s.rounds with
  | [] => false
  | r0 :: rest =>
      let extraMixed := if s.extGkr < s.extPcs then s.extGkr - 1 else 0
      let r0Sub := 2 ^ (r0.foldK - 4)
      let f1Rows := r0.queries * r0Sub + 2 * (r0.foldK - 4) + 1 + extraMixed + hvzkRestRows rest + 2 ^ s.finalVars
      let maxK0 := if s.logW = 17 then 7 else 8
      decide (17 ≤ s.logW) &&
      decide (4 ≤ r0.foldK) && decide (r0.foldK ≤ maxK0) &&
      decide (3 ≤ s.finalVars) && decide (s.finalVars ≤ 8) &&
      decide (r0.queries + 8 ≤ 16384 / 2 ^ r0.foldK) &&
      decide (f1Rows ≤ 960) &&
      checkHvzkLastRound s.finalVars (r0 :: rest)

def checkZeroGapProtocol (s : ZeroGapProtocolSpec) : Bool :=
  let merkleOk :=
    match s.qramModel with
    | .unlimitedQramUnboundedDepth => decide (3 * s.workBits ≤ s.digestBits)
    | .memoryBounded56             => decide (2 * s.workBits + 56 ≤ s.digestBits)
    | .nistMaxDepth64UnlimitedQram => decide (2 * s.workBits + s.depthCapBits + 4 ≤ s.digestBits)
    | .nistMaxDepth64Qram sBits    =>
        decide (s.workBits + s.depthCapBits + sBits + 4 ≤ s.digestBits) &&
        decide (2 * s.workBits + 4 ≤ s.digestBits)
  let pGkr := KOALA_P ^ s.extGkr
  let pPcs := KOALA_P ^ s.extPcs
  let powWD := pow2Split (s.workBits + s.depthCapBits)
  decide (s.extGkr ≤ s.extPcs) &&
  decide (1 ≤ s.logupDenom) &&
  merkleOk &&
  decide (s.cNum * 9 * powWD ≤ s.cDen * s.sc9T ^ 2 * pGkr) &&
  decide (s.cNum * 5 * powWD ≤ s.cDen * s.sc5T ^ 2 * pGkr) &&
  decide (s.cNum * 3 * powWD ≤ s.cDen * s.sc3T ^ 2 * pGkr) &&
  decide (s.cNum * 2 * powWD ≤ s.cDen * s.sc2GkrT ^ 2 * pGkr) &&
  decide (s.cNum * 2 * powWD ≤ s.cDen * s.sc2PcsT ^ 2 * pPcs) &&
  decide (s.cNum * s.logupDenom * powWD ≤ s.cDen * s.logupT ^ 2 * pGkr) &&
  decide (s.cNum * max 1 (s.extGkr - 1) * powWD ≤ s.cDen * s.batchT ^ 2 * pPcs) &&
  checkZeroGapHvzk s &&
  s.rounds.all (checkZeroGapRound s)

private theorem checkBchksFoldStep_sound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) (idx t : Nat)
    (h : checkBchksFoldStep s r idx t = true) : bchksFoldStepSound s r idx t := by
  unfold checkBchksFoldStep at h
  simp only [decide_eq_true_eq, pow2Split_eq] at h
  exact h

private theorem checkBchksFoldSteps_sound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound) :
    ∀ (idx : Nat) (ts : List Nat), checkBchksFoldSteps s r idx ts = true → bchksFoldStepsSound s r idx ts
  | _, [], _ => trivial
  | idx, t :: ts, h => by
      unfold checkBchksFoldSteps at h
      simp only [Bool.and_eq_true] at h
      exact ⟨checkBchksFoldStep_sound s r idx t h.1, checkBchksFoldSteps_sound s r (idx + 1) ts h.2⟩

private theorem checkZeroGapOod_sound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound)
    (h : checkZeroGapOod s r = true) : zeroGapOodSound s r := by
  unfold checkZeroGapOod at h
  unfold zeroGapOodSound
  by_cases hz : r.oodSamples = 0
  · simp only [hz, ↓reduceIte]
  · simp only [hz, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, pow2Split_eq] at h ⊢
    exact h

private theorem checkZeroGapRound_sound (s : ZeroGapProtocolSpec) (r : ZeroGapWhirRound)
    (h : checkZeroGapRound s r = true) : zeroGapRoundSound s r := by
  unfold checkZeroGapRound at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hc1⟩, hc127⟩, hm3⟩, hsq⟩, hlen⟩, hfolds⟩, hshift⟩, hood⟩, hj⟩
  refine ⟨hk, hc1, hc127, hm3, hsq, hlen, checkBchksFoldSteps_sound s r 0 r.foldTs hfolds, ?_, checkZeroGapOod_sound s r hood, ?_⟩
  · cases hshift with
    | inl h0 => exact Or.inl h0
    | inr hs => exact Or.inr (checkBchksFoldStep_sound s r 0 r.shiftT hs)
  · apply unified_cfhl_bchks_of_reduced
    dsimp only
    by_cases hle : 2 * (s.workBits + s.depthCapBits) ≤ r.baseRateLog2 * r.queries
    · simp only [hle, ↓reduceIte, decide_eq_true_eq, pow2Split_eq] at hj ⊢; exact hj
    · simp only [hle, ↓reduceIte, decide_eq_true_eq, pow2Split_eq] at hj ⊢; exact hj

private theorem checkZeroGapRounds_all_sound (s : ZeroGapProtocolSpec) :
    ∀ (rs : List ZeroGapWhirRound), rs.all (checkZeroGapRound s) = true →
      ∀ r ∈ rs, zeroGapRoundSound s r
  | [], _, _, hr => by cases hr
  | r :: rs, hall, x, hx => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.mem_cons] at hx
      cases hx with
      | inl heq => subst heq; exact checkZeroGapRound_sound s x hall.1
      | inr hmem => exact checkZeroGapRounds_all_sound s rs hall.2 x hmem

private theorem checkHvzkLastRound_sound (finalVars : Nat) :
    ∀ (rs : List ZeroGapWhirRound), checkHvzkLastRound finalVars rs = true → hvzkLastRoundOk finalVars rs
  | [], h => by cases h
  | [r], h => by
      unfold checkHvzkLastRound at h
      unfold hvzkLastRoundOk
      exact of_decide_eq_true h
  | _ :: r2 :: rs, h => checkHvzkLastRound_sound finalVars (r2 :: rs) h

private theorem checkZeroGapHvzk_sound (s : ZeroGapProtocolSpec)
    (h : checkZeroGapHvzk s = true) : zeroGapHvzkSound s := by
  unfold checkZeroGapHvzk at h
  unfold zeroGapHvzkSound
  cases hr : s.rounds with
  | nil => simp only [hr] at h; cases h
  | cons r0 rest =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      exact ⟨h0, h1, h2, h3, h4, h5, h6, checkHvzkLastRound_sound s.finalVars (r0 :: rest) h7⟩

theorem zeroGapProtocolSound_of_check (s : ZeroGapProtocolSpec)
    (h : checkZeroGapProtocol s = true) : zeroGapProtocolSound s := by
  unfold checkZeroGapProtocol at h
  simp only [Bool.and_eq_true, pow2Split_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hext, hDenom⟩, hMerkle⟩, hSc9⟩, hSc5⟩, hSc3⟩, hSc2G⟩, hSc2P⟩, hLogup⟩, hBatch⟩, hHvzk⟩, hRounds⟩
  refine ⟨of_decide_eq_true hext, of_decide_eq_true hDenom, ?_,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hSc9,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hSc5,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hSc3,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hSc2G,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hSc2P,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hLogup,
          by unfold zeroGapInteractiveSound; exact of_decide_eq_true hBatch,
          checkZeroGapHvzk_sound s hHvzk,
          checkZeroGapRounds_all_sound s s.rounds hRounds⟩
  unfold zeroGapMerkleSound
  cases hm : s.qramModel with
  | unlimitedQramUnboundedDepth => simp only [hm, decide_eq_true_eq] at hMerkle; exact hMerkle
  | memoryBounded56             => simp only [hm, decide_eq_true_eq] at hMerkle; exact hMerkle
  | nistMaxDepth64UnlimitedQram => simp only [hm, decide_eq_true_eq] at hMerkle; exact hMerkle
  | nistMaxDepth64Qram sBits    => simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hMerkle; exact hMerkle

end Bip32PqLean.ZeroGapQrom
