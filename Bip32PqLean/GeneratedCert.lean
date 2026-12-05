import Bip32PqLean.WhirSoundness

/-!
# Auto-Generated Lean 4 Frontier Soundness Certificates
Emitted automatically by `bip32-pq-opt --emit-lean`. Do not hand-edit.
-/

namespace Bip32PqLean.GeneratedCert

open Bip32PqLean.WhirSoundness

/-- `frontierPq100Johnson` | GKR+WHIR (31b KoalaBear) | 22678 B exp / 25147 B worst | ~135.5 ms est prover -/
def frontierPq100Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 22, powBits := 24, targetBits := 100 }
  , { invRate := 2 ^ 12, queries := 15, powBits := 20, targetBits := 100 }
  ]

theorem frontierPq100Johnson_sound :
    scheduleSound .johnsonBound .quantumQROM frontierPq100Johnson := by
  unfold frontierPq100Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `frontierCl128Johnson` | GKR+WHIR (31b KoalaBear) | 25615 B exp / 28447 B worst | ~549.6 ms est prover -/
def frontierCl128Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 25, powBits := 28, targetBits := 128 }
  , { invRate := 2 ^ 11, queries := 19, powBits := 24, targetBits := 128 }
  ]

theorem frontierCl128Johnson_sound :
    scheduleSound .johnsonBound .classicalROM frontierCl128Johnson := by
  unfold frontierCl128Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `frontierCl128Capacity` | GKR+WHIR (31b KoalaBear) | 12375 B exp / 13342 B worst | ~161.5 ms est prover -/
def frontierCl128Capacity : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 13, powBits := 24, targetBits := 128 }
  , { invRate := 2 ^ 13, queries := 8, powBits := 24, targetBits := 128 }
  ]

theorem frontierCl128Capacity_sound :
    scheduleSound .capacityBound .classicalROM frontierCl128Capacity := by
  unfold frontierCl128Capacity
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Pq100Johnson` | GKR+WHIR (31b KoalaBear) | 35655 B exp / 38124 B worst | ~1264.0 ms est prover -/
def e2eBip86Pq100Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 22, powBits := 24, targetBits := 100 }
  , { invRate := 2 ^ 12, queries := 15, powBits := 20, targetBits := 100 }
  ]

theorem e2eBip86Pq100Johnson_sound :
    scheduleSound .johnsonBound .quantumQROM e2eBip86Pq100Johnson := by
  unfold e2eBip86Pq100Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Cl128Johnson` | GKR+WHIR (31b KoalaBear) | 39620 B exp / 42292 B worst | ~1797.4 ms est prover -/
def e2eBip86Cl128Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 25, powBits := 28, targetBits := 128 }
  , { invRate := 2 ^ 12, queries := 17, powBits := 26, targetBits := 128 }
  ]

theorem e2eBip86Cl128Johnson_sound :
    scheduleSound .johnsonBound .classicalROM e2eBip86Cl128Johnson := by
  unfold e2eBip86Cl128Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Cl128Capacity` | GKR+WHIR (31b KoalaBear) | 19604 B exp / 20969 B worst | ~1611.7 ms est prover -/
def e2eBip86Cl128Capacity : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 13, powBits := 24, targetBits := 128 }
  , { invRate := 2 ^ 12, queries := 9, powBits := 24, targetBits := 128 }
  , { invRate := 2 ^ 15, queries := 7, powBits := 24, targetBits := 128 }
  ]

theorem e2eBip86Cl128Capacity_sound :
    scheduleSound .capacityBound .classicalROM e2eBip86Cl128Capacity := by
  unfold e2eBip86Cl128Capacity
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

end Bip32PqLean.GeneratedCert
