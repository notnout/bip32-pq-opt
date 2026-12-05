import Bip32PqLean.WhirSoundness

/-!
# Auto-Generated Lean 4 Frontier Soundness Certificates
Emitted automatically by `bip32-pq-opt --emit-lean`. Do not hand-edit.
-/

namespace Bip32PqLean.GeneratedCert

open Bip32PqLean.WhirSoundness

/-- `frontierPq100Johnson` | GKR+WHIR (31b KoalaBear) | 22678 B exp / 25147 B worst | ~536.8 ms est prover -/
def frontierPq100Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 22, powBits := 28, targetBits := 102 }
  , { invRate := 2 ^ 12, queries := 15, powBits := 24, targetBits := 102 }
  ]

theorem frontierPq100Johnson_sound :
    scheduleSound .johnsonBound .quantumQROM frontierPq100Johnson := by
  unfold frontierPq100Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `frontierCl128Johnson` | GKR+WHIR (31b KoalaBear) | 26091 B exp / 29019 B worst | ~273.6 ms est prover -/
def frontierCl128Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 26, powBits := 26, targetBits := 130 }
  , { invRate := 2 ^ 11, queries := 19, powBits := 26, targetBits := 130 }
  ]

theorem frontierCl128Johnson_sound :
    scheduleSound .johnsonBound .classicalROM frontierCl128Johnson := by
  unfold frontierCl128Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `frontierCl128Capacity` | GKR+WHIR (31b KoalaBear) | 12375 B exp / 13342 B worst | ~206.1 ms est prover -/
def frontierCl128Capacity : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 13, powBits := 25, targetBits := 129 }
  , { invRate := 2 ^ 13, queries := 8, powBits := 25, targetBits := 129 }
  ]

theorem frontierCl128Capacity_sound :
    scheduleSound .capacityBound .classicalROM frontierCl128Capacity := by
  unfold frontierCl128Capacity
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Pq100Johnson` | GKR+WHIR (31b KoalaBear) | 42304 B exp / 46009 B worst | ~2382.7 ms est prover -/
def e2eBip86Pq100Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 7, queries := 26, powBits := 26, targetBits := 103 }
  , { invRate := 2 ^ 12, queries := 15, powBits := 26, targetBits := 103 }
  , { invRate := 2 ^ 14, queries := 13, powBits := 24, targetBits := 103 }
  ]

theorem e2eBip86Pq100Johnson_sound :
    scheduleSound .johnsonBound .quantumQROM e2eBip86Pq100Johnson := by
  unfold e2eBip86Pq100Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Cl128Johnson` | GKR+WHIR (31b KoalaBear) | 48513 B exp / 52825 B worst | ~2458.9 ms est prover -/
def e2eBip86Cl128Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 7, queries := 30, powBits := 26, targetBits := 131 }
  , { invRate := 2 ^ 12, queries := 18, powBits := 26, targetBits := 131 }
  , { invRate := 2 ^ 14, queries := 15, powBits := 26, targetBits := 131 }
  ]

theorem e2eBip86Cl128Johnson_sound :
    scheduleSound .johnsonBound .classicalROM e2eBip86Cl128Johnson := by
  unfold e2eBip86Cl128Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Cl128Capacity` | GKR+WHIR (31b KoalaBear) | 22171 B exp / 23668 B worst | ~2308.0 ms est prover -/
def e2eBip86Cl128Capacity : List WhirRoundSpec :=
  [ { invRate := 2 ^ 7, queries := 15, powBits := 26, targetBits := 130 }
  , { invRate := 2 ^ 12, queries := 9, powBits := 26, targetBits := 130 }
  , { invRate := 2 ^ 13, queries := 8, powBits := 26, targetBits := 130 }
  ]

theorem e2eBip86Cl128Capacity_sound :
    scheduleSound .capacityBound .classicalROM e2eBip86Cl128Capacity := by
  unfold e2eBip86Cl128Capacity
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

end Bip32PqLean.GeneratedCert
