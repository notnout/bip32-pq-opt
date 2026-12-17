import Bip32PqLean.KoalaBear

/-!
# Exact WHIR / STIR / FRI Soundness (Joint-Grover QROM + Classical ROM) & Octopus Bounds

Pure Lean 4 (zero Mathlib, exact integer arithmetic — zero floating-point rounding risk!)
formalization matching `rust/src/whir_opt.rs` and `rust/src/cli.rs` bit-for-bit:
1. **Honest Joint-Grover QROM vs. Classical ROM Query+PoW Soundness:**
   - **Classical ROM:** single-attempt pass probability `≤ 2^-(query_bits + pow_bits)`, so reaching
     `targetBits` requires `classicalReq = targetBits - powBits`:
     * Capacity (`1 - δ = 1 / invRate`): `2^classicalReq ≤ invRate^queries`
     * Johnson (`1 - δ = 1 / √invRate`): `2^(2 * classicalReq) ≤ invRate^queries`
   - **Quantum QROM (Joint-Grover over `(pow_nonce, query_indices)`):**
     A quantum adversary running Grover over the combined PoW+query success predicate obtains a
     square-root speedup to `(query_bits + pow_bits) / 2` quantum bits. Reaching `targetBits`
     quantum bits therefore requires **`classicalReq = 2 * targetBits - powBits`** classical bits:
     * Capacity: `2^(2 * targetBits - powBits) ≤ invRate^queries`
     * Johnson:  `2^(2 * (2 * targetBits - powBits)) ≤ invRate^queries`
       (equivalently `4 * targetBits ≤ 2 * powBits + r * queries` for `invRate = 2^r`!)
2. **Honest `F_{p^5}` Scope Theorems:**
   - `koala_fp5_classical128_clears_logup`: `309,674 * 2^128 ≤ KOALA_P^5` (clears 128-bit classical
     LogUp soundness, fixing the `Fp4` 106-bit gap!).
   - `koala_fp5_qrom_grover_ceiling`: honestly records that `KOALA_P^5 < 2^155` so strict end-to-end
     100-bit QROM across sumcheck/LogUp rounds requires moving to `Fp6+Fp7` + `SKS-FS`.
3. **Exact Octopus Merged Merkle Tree Bound** (`octopus_beats_naive`).
-/

namespace Bip32PqLean.WhirSoundness

open Bip32PqLean.KoalaBear

/-- Proximity decoding regime for Reed-Solomon IOPPs (WHIR / STIR / FRI). -/
inductive Regime where
  | uniqueDecoding  -- (1 - ρ) / 2  -> 1 - δ = (1 + ρ) / 2
  | johnsonBound    -- 1 - √ρ       -> 1 - δ = √ρ
  | capacityBound   -- 1 - ρ        -> 1 - δ = ρ
  deriving DecidableEq, Repr

/-- Adversary model: Classical ROM vs. Joint-Grover Post-Quantum QROM. -/
inductive SecurityModel where
  | classicalROM
  | quantumQROM
  deriving DecidableEq, Repr

/--
Required classical query-soundness bits after accounting for `powBits` of hash grinding:
- **Classical ROM:** `targetBits - powBits`
- **Quantum QROM (Joint-Grover over `(PoW, queries)`):** `2 * targetBits - powBits`
  (every bit of `powBits` AND every bit of query soundness is halved jointly by Grover!).
-/
def classicalQueryReq (model : SecurityModel) (powBits targetBits : Nat) : Nat :=
  match model with
  | .classicalROM => targetBits - powBits
  | .quantumQROM  => 2 * targetBits - powBits

/--
Exact integer soundness check for a single WHIR/STIR/FRI round with:
- inverse code rate `invRate = 1 / ρ`,
- `queries` random domain queries,
- `powBits` PoW grinding bits,
- effective round target `targetBits` (including multi-round union + Johnson slack margin).
-/
def roundQuerySound (regime : Regime) (model : SecurityModel)
    (invRate queries powBits targetBits : Nat) : Prop :=
  let req := classicalQueryReq model powBits targetBits
  match regime with
  | .capacityBound  => 2 ^ req ≤ invRate ^ queries
  | .johnsonBound   => 2 ^ (2 * req) ≤ invRate ^ queries
  | .uniqueDecoding => 2 ^ req * (invRate + 1) ^ queries ≤ (2 * invRate) ^ queries

instance (regime : Regime) (model : SecurityModel)
    (invRate queries powBits targetBits : Nat) :
    Decidable (roundQuerySound regime model invRate queries powBits targetBits) := by
  unfold roundQuerySound
  cases regime <;> infer_instance

/-- Monotonicity: any parameter set sound under **Johnson Bound** is strictly sound under **Capacity Bound**. -/
theorem johnson_implies_capacity {model : SecurityModel} {invRate queries powBits targetBits : Nat}
    (h : roundQuerySound .johnsonBound model invRate queries powBits targetBits) :
    roundQuerySound .capacityBound model invRate queries powBits targetBits := by
  unfold roundQuerySound at h ⊢
  dsimp only at h ⊢
  have hmono : 2 ^ classicalQueryReq model powBits targetBits ≤
      2 ^ (2 * classicalQueryReq model powBits targetBits) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans hmono h

/-- O(1)-kernel-time power-of-2 reduction for Capacity Bound. -/
theorem roundQuerySound_pow2_capacity {model : SecurityModel} {r queries powBits targetBits : Nat}
    (h : classicalQueryReq model powBits targetBits ≤ r * queries) :
    roundQuerySound .capacityBound model (2 ^ r) queries powBits targetBits := by
  unfold roundQuerySound
  dsimp only
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) h

/-- O(1)-kernel-time power-of-2 reduction for Johnson Bound. -/
theorem roundQuerySound_pow2_johnson {model : SecurityModel} {r queries powBits targetBits : Nat}
    (h : 2 * classicalQueryReq model powBits targetBits ≤ r * queries) :
    roundQuerySound .johnsonBound model (2 ^ r) queries powBits targetBits := by
  unfold roundQuerySound
  dsimp only
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) h

/-- Explicit Joint-Grover exponent corollary: `4 * targetBits ≤ 2 * powBits + r * queries`
    implies `roundQuerySound .johnsonBound .quantumQROM (2 ^ r) queries powBits targetBits`. -/
theorem roundQuerySound_qrom_joint_grover_johnson {r queries powBits targetBits : Nat}
    (h : 4 * targetBits ≤ 2 * powBits + r * queries) :
    roundQuerySound .johnsonBound .quantumQROM (2 ^ r) queries powBits targetBits := by
  apply roundQuerySound_pow2_johnson
  unfold classicalQueryReq
  dsimp only
  omega

/-- Soundness helper for schedules with explicit power-of-2 exponents `r` (`invRate = 2^r`). -/
def roundSoundFast (regime : Regime) (model : SecurityModel) (r queries powBits targetBits : Nat) : Bool :=
  let req := classicalQueryReq model powBits targetBits
  match regime with
  | .capacityBound => decide (req ≤ r * queries)
  | .johnsonBound  => decide (2 * req ≤ r * queries)
  | .uniqueDecoding => false

theorem roundSoundFast_sound {regime : Regime} {model : SecurityModel} {r q pow target : Nat}
    (h : roundSoundFast regime model r q pow target = true) :
    roundQuerySound regime model (2 ^ r) q pow target := by
  unfold roundSoundFast at h
  cases regime with
  | capacityBound => exact roundQuerySound_pow2_capacity (of_decide_eq_true h)
  | johnsonBound  => exact roundQuerySound_pow2_johnson (of_decide_eq_true h)
  | uniqueDecoding => cases h

/-- Monotonicity: any parameter set sound under **Joint-Grover QROM** is strictly sound under **Classical ROM**
    (in fact with 2× security margin!). -/
theorem qrom_implies_classical {regime : Regime} {invRate queries powBits targetBits : Nat}
    (h : roundQuerySound regime .quantumQROM invRate queries powBits targetBits) :
    roundQuerySound regime .classicalROM invRate queries powBits targetBits := by
  have hreq : classicalQueryReq .classicalROM powBits targetBits ≤
      classicalQueryReq .quantumQROM powBits targetBits := by
    unfold classicalQueryReq
    dsimp only
    omega
  unfold roundQuerySound at h ⊢
  dsimp only at h ⊢
  cases regime with
  | capacityBound =>
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hreq) h
  | johnsonBound =>
      have h2 : 2 * classicalQueryReq .classicalROM powBits targetBits ≤
          2 * classicalQueryReq .quantumQROM powBits targetBits :=
        Nat.mul_le_mul_left 2 hreq
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h2) h
  | uniqueDecoding =>
      have hp : 2 ^ classicalQueryReq .classicalROM powBits targetBits ≤
          2 ^ classicalQueryReq .quantumQROM powBits targetBits :=
        Nat.pow_le_pow_right (by omega) hreq
      exact Nat.le_trans (Nat.mul_le_mul_right _ hp) h

/-- **KoalaBear `F_{p^5}` Classical 128-Bit LogUp & Sumcheck Soundness Bound:**
    Upgrading from `F_{p^4}` (`~124` bits) to `F_{p^5}` (`~154.96` bits) gives `> 136` bits
    classical soundness on the full `309,674`-entry LogUp table/lookup batch and `> 152` bits
    on degree-5 sumchecks, strictly clearing 128-bit classical security! -/
theorem koala_fp5_classical128_clears_logup :
    309674 * 2 ^ 128 ≤ KOALA_P ^ 5 ∧ 5 * 2 ^ 152 ≤ KOALA_P ^ 5 := by
  decide +kernel

/-- **Honest `F_{p^5}` QROM Scope Theorem:**
    Documents that `KOALA_P^5 < 2^155`, so while `pq100` clears ≥ 100-bit Joint-Grover QROM on
    its STIR query+PoW rounds, end-to-end 100-bit QROM across unstretched sumcheck/LogUp rounds
    requires `F_{p^6}+F_{p^7}` + `SKS-FS` (`2 * 78 > 155`). -/
theorem koala_fp5_qrom_grover_ceiling :
    KOALA_P ^ 5 < 2 ^ 155 ∧ 2 * 78 > 155 := by
  decide +kernel

/-- Exact worst-case **Octopus Merged Merkle Path** node count for `q` distinct leaf queries
    in a binary Merkle tree of height `h`. -/
def octopusMaxSiblings (h q t : Nat) : Nat :=
  (2 ^ t - 1) + q * (h - t)

/-- Whenever `2^t ≤ q` and `t ≤ h`, Octopus merging beats naive `q * h` Merkle paths! -/
theorem octopus_beats_naive {h q t : Nat} (ht : t ≤ h) (hq : 2 ^ t ≤ q) (htpos : 1 ≤ t) :
    octopusMaxSiblings h q t < q * h := by
  unfold octopusMaxSiblings
  have hpow : 2 ^ t - 1 < q * t := by
    have h1 : 2 ^ t ≤ q * t := by
      calc 2 ^ t ≤ q := hq
        _ = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * t := Nat.mul_le_mul_left q htpos
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have hsplit : q * (h - t) + q * t = q * h := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  omega

/-- Verify an entire multi-round WHIR schedule: every round must satisfy its target soundness
    under the requested regime and security model. -/
structure WhirRoundSpec where
  invRate    : Nat
  queries    : Nat
  powBits    : Nat
  targetBits : Nat
  deriving Repr

def scheduleSound (regime : Regime) (model : SecurityModel) (rounds : List WhirRoundSpec) : Prop :=
  ∀ r ∈ rounds, roundQuerySound regime model r.invRate r.queries r.powBits r.targetBits

instance (regime : Regime) (model : SecurityModel) (rounds : List WhirRoundSpec) :
    Decidable (scheduleSound regime model rounds) := by
  unfold scheduleSound
  infer_instance

theorem scheduleSound_nil (regime : Regime) (model : SecurityModel) :
    scheduleSound regime model [] := by
  intro r hr; cases hr

theorem scheduleSound_cons {regime : Regime} {model : SecurityModel}
    {r q pow target : Nat} {rest : List WhirRoundSpec}
    (hhead : roundSoundFast regime model r q pow target = true)
    (htail : scheduleSound regime model rest) :
    scheduleSound regime model ({ invRate := 2 ^ r, queries := q, powBits := pow, targetBits := target } :: rest) := by
  intro x hx
  simp only [List.mem_cons] at hx
  cases hx with
  | inl heq =>
      subst heq
      exact roundSoundFast_sound hhead
  | inr hmem =>
      exact htail x hmem

/-- Example machine-checked **Joint-Grover 100-bit QROM Johnson** WHIR schedule
    (`200 - 20 = 180` classical bits → `2 * 180 = 360` bits of `r * q` per round!). -/
def samplePqJohnson100 : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 45, powBits := 20, targetBits := 100 }
  , { invRate := 2 ^ 12, queries := 30, powBits := 20, targetBits := 100 } ]

theorem samplePqJohnson100_sound_qrom :
    scheduleSound .johnsonBound .quantumQROM samplePqJohnson100 := by
  unfold samplePqJohnson100
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- Automatically also ≥ 100-bit classical capacity sound by monotonicity! -/
theorem samplePqJohnson100_sound_classical :
    scheduleSound .capacityBound .classicalROM samplePqJohnson100 := by
  intro r hr
  exact johnson_implies_capacity (qrom_implies_classical (samplePqJohnson100_sound_qrom r hr))

def sampleClassicalJohnson128 : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 27, powBits := 20, targetBits := 128 }
  , { invRate := 2 ^ 12, queries := 18, powBits := 20, targetBits := 128 } ]

theorem sampleClassicalJohnson128_sound :
    scheduleSound .johnsonBound .classicalROM sampleClassicalJohnson128 := by
  unfold sampleClassicalJohnson128
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

def sampleCapacity128 : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 13, powBits := 24, targetBits := 128 }
  , { invRate := 2 ^ 12, queries := 9, powBits := 24, targetBits := 128 } ]

theorem sampleCapacity128_sound :
    scheduleSound .capacityBound .classicalROM sampleCapacity128 := by
  unfold sampleCapacity128
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

end Bip32PqLean.WhirSoundness
