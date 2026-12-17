import Bip32PqLean.WhirSoundness
import Bip32PqLean.ZeroGapQrom

/-!
# Auto-Generated Lean 4 Frontier & Strict-QROM Zero-Gap Soundness Certificates
Emitted automatically by `bip32-pq-opt --emit-lean`. Do not hand-edit.
-/

namespace Bip32PqLean.GeneratedCert

open Bip32PqLean.WhirSoundness
open Bip32PqLean.ZeroGapQrom

/-- `frontierPq100Johnson` | GKR+WHIR (31b KoalaBear) | 42568 B exp / 47708 B worst | ~180.0 ms est prover (eff_target=102b) -/
def frontierPq100Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 45, powBits := 24, targetBits := 102 }
  , { invRate := 2 ^ 12, queries := 30, powBits := 24, targetBits := 102 }
  ]

theorem frontierPq100Johnson_sound :
    scheduleSound .johnsonBound .quantumQROM frontierPq100Johnson := by
  unfold frontierPq100Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `frontierCl128Johnson` | GKR+WHIR (31b KoalaBear) | 27247 B exp / 30175 B worst | ~307.5 ms est prover (eff_target=130b) -/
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

/-- `frontierCl128Capacity` | GKR+WHIR (31b KoalaBear) | 12950 B exp / 13917 B worst | ~236.6 ms est prover (eff_target=129b) -/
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

/-- `e2eBip86Pq100Johnson` | GKR+WHIR (31b KoalaBear) | 58013 B exp / 62859 B worst | ~1518.5 ms est prover (eff_target=102b) -/
def e2eBip86Pq100Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 44, powBits := 28, targetBits := 102 }
  , { invRate := 2 ^ 13, queries := 28, powBits := 22, targetBits := 102 }
  ]

theorem e2eBip86Pq100Johnson_sound :
    scheduleSound .johnsonBound .quantumQROM e2eBip86Pq100Johnson := by
  unfold e2eBip86Pq100Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Cl128Johnson` | GKR+WHIR (31b KoalaBear) | 37135 B exp / 39827 B worst | ~1282.9 ms est prover (eff_target=130b) -/
def e2eBip86Cl128Johnson : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 26, powBits := 26, targetBits := 130 }
  , { invRate := 2 ^ 13, queries := 16, powBits := 26, targetBits := 130 }
  ]

theorem e2eBip86Cl128Johnson_sound :
    scheduleSound .johnsonBound .classicalROM e2eBip86Cl128Johnson := by
  unfold e2eBip86Cl128Johnson
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86Cl128Capacity` | GKR+WHIR (31b KoalaBear) | 19094 B exp / 20459 B worst | ~1650.6 ms est prover (eff_target=130b) -/
def e2eBip86Cl128Capacity : List WhirRoundSpec :=
  [ { invRate := 2 ^ 8, queries := 13, powBits := 26, targetBits := 130 }
  , { invRate := 2 ^ 12, queries := 9, powBits := 25, targetBits := 130 }
  , { invRate := 2 ^ 15, queries := 7, powBits := 25, targetBits := 130 }
  ]

theorem e2eBip86Cl128Capacity_sound :
    scheduleSound .capacityBound .classicalROM e2eBip86Cl128Capacity := by
  unfold e2eBip86Cl128Capacity
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  refine scheduleSound_cons (by decide) ?_
  exact scheduleSound_nil _ _

/-- `e2eBip86StrictMixedMc` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (pq100-strict) | Mixed F_{p^6}+F_{p^7} | 256b digest -/
def e2eBip86StrictMixedMc : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 100, cNum := 201, cDen := 100, logW := 18, logupDenom := 70000
  , extGkr := 6, extPcs := 7, digestBits := 256, qramModel := .memoryBounded56
  , sc9T := 558, sc5T := 416, sc3T := 322, sc2GkrT := 263, sc2PcsT := 1, logupT := 49156, batchT := 1, finalVars := 8
  , rounds :=
      [ { domBaseLog2 := 23, cosetCount := 64, baseRateLog2 := 5, sqrtRCeil := 46, foldK := 6, bchksM := 6, foldTs := [2517571, 1780192, 1258786, 890096, 629393, 445048], shiftT := 0, oodSamples := 0, tEff := 10528508, kBranches := 16, pPow := 12, queries := 28 }
      , { domBaseLog2 := 20, cosetCount := 64, baseRateLog2 := 8, sqrtRCeil := 128, foldK := 4, bchksM := 5, foldTs := [2765865, 1955762, 1382933, 977881], shiftT := 2765865, oodSamples := 2, tEff := 9795280, kBranches := 16, pPow := 12, queries := 22 }
      ]
  }

theorem e2eBip86StrictMixedMc_zerogap_sound :
    zeroGapProtocolSound e2eBip86StrictMixedMc := by
  exact zeroGapProtocolSound_of_check e2eBip86StrictMixedMc (by decide)

/-- `e2eBip86Nist64Q88` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (nist64) | Mixed F_{p^5}+F_{p^6} | 256b digest -/
def e2eBip86Nist64Q88 : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 64, cNum := 201, cDen := 100, logW := 18, logupDenom := 70000
  , extGkr := 5, extPcs := 6, digestBits := 256, qramModel := .nistMaxDepth64Qram 88
  , sc9T := 99, sc5T := 74, sc3T := 57, sc2GkrT := 47, sc2PcsT := 1, logupT := 8656, batchT := 1, finalVars := 8
  , rounds :=
      [ { domBaseLog2 := 23, cosetCount := 64, baseRateLog2 := 5, sqrtRCeil := 46, foldK := 6, bchksM := 4, foldTs := [176788, 125008, 88394, 62504, 44197, 31252], shiftT := 0, oodSamples := 0, tEff := 171258, kBranches := 1, pPow := 200, queries := 23 }
      , { domBaseLog2 := 20, cosetCount := 64, baseRateLog2 := 8, sqrtRCeil := 128, foldK := 4, bchksM := 5, foldTs := [487027, 344380, 243514, 172190], shiftT := 487027, oodSamples := 2, tEff := 1336891, kBranches := 1, pPow := 200, queries := 17 }
      ]
  }

theorem e2eBip86Nist64Q88_zerogap_sound :
    zeroGapProtocolSound e2eBip86Nist64Q88 := by
  exact zeroGapProtocolSound_of_check e2eBip86Nist64Q88 (by decide)

/-- `e2eBip86Nist64Sha224` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (nist64-224) | Mixed F_{p^5}+F_{p^6} | 224b digest -/
def e2eBip86Nist64Sha224 : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 64, cNum := 201, cDen := 100, logW := 18, logupDenom := 70000
  , extGkr := 5, extPcs := 6, digestBits := 224, qramModel := .nistMaxDepth64Qram 56
  , sc9T := 99, sc5T := 74, sc3T := 57, sc2GkrT := 47, sc2PcsT := 1, logupT := 8656, batchT := 1, finalVars := 8
  , rounds :=
      [ { domBaseLog2 := 23, cosetCount := 64, baseRateLog2 := 5, sqrtRCeil := 46, foldK := 6, bchksM := 4, foldTs := [176788, 125008, 88394, 62504, 44197, 31252], shiftT := 0, oodSamples := 0, tEff := 171258, kBranches := 1, pPow := 200, queries := 23 }
      , { domBaseLog2 := 20, cosetCount := 64, baseRateLog2 := 8, sqrtRCeil := 128, foldK := 4, bchksM := 5, foldTs := [487027, 344380, 243514, 172190], shiftT := 487027, oodSamples := 2, tEff := 1336891, kBranches := 1, pPow := 200, queries := 17 }
      ]
  }

theorem e2eBip86Nist64Sha224_zerogap_sound :
    zeroGapProtocolSound e2eBip86Nist64Sha224 := by
  exact zeroGapProtocolSound_of_check e2eBip86Nist64Sha224 (by decide)

/-- `reducedLog17Nist64` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (nist64) | Mixed F_{p^5}+F_{p^6} | 256b digest -/
def reducedLog17Nist64 : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 64, cNum := 201, cDen := 100, logW := 17, logupDenom := 70000
  , extGkr := 5, extPcs := 6, digestBits := 256, qramModel := .nistMaxDepth64Qram 88
  , sc9T := 99, sc5T := 74, sc3T := 57, sc2GkrT := 47, sc2PcsT := 1, logupT := 8656, batchT := 1, finalVars := 7
  , rounds :=
      [ { domBaseLog2 := 22, cosetCount := 64, baseRateLog2 := 5, sqrtRCeil := 46, foldK := 6, bchksM := 4, foldTs := [125008, 88394, 62504, 44197, 31252, 22099], shiftT := 0, oodSamples := 0, tEff := 1086190, kBranches := 1, pPow := 200, queries := 22 }
      , { domBaseLog2 := 20, cosetCount := 64, baseRateLog2 := 9, sqrtRCeil := 182, foldK := 4, bchksM := 4, foldTs := [497306, 351648, 248653, 175824], shiftT := 497306, oodSamples := 2, tEff := 1078856, kBranches := 1, pPow := 200, queries := 16 }
      ]
  }

theorem reducedLog17Nist64_zerogap_sound :
    zeroGapProtocolSound reducedLog17Nist64 := by
  exact zeroGapProtocolSound_of_check reducedLog17Nist64 (by decide)

/-- `reducedLog17Strict` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (pq100-strict) | Mixed F_{p^6}+F_{p^7} | 256b digest -/
def reducedLog17Strict : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 100, cNum := 201, cDen := 100, logW := 17, logupDenom := 70000
  , extGkr := 6, extPcs := 7, digestBits := 256, qramModel := .memoryBounded56
  , sc9T := 558, sc5T := 416, sc3T := 322, sc2GkrT := 263, sc2PcsT := 1, logupT := 49156, batchT := 1, finalVars := 8
  , rounds :=
      [ { domBaseLog2 := 22, cosetCount := 64, baseRateLog2 := 5, sqrtRCeil := 46, foldK := 6, bchksM := 5, foldTs := [1172439, 829040, 586220, 414520, 293110, 207260], shiftT := 0, oodSamples := 0, tEff := 13037518, kBranches := 16, pPow := 12, queries := 28 }
      , { domBaseLog2 := 20, cosetCount := 64, baseRateLog2 := 9, sqrtRCeil := 182, foldK := 3, bchksM := 4, foldTs := [2824238, 1997038, 1412119], shiftT := 2824238, oodSamples := 2, tEff := 3515575, kBranches := 16, pPow := 12, queries := 21 }
      ]
  }

theorem reducedLog17Strict_zerogap_sound :
    zeroGapProtocolSound reducedLog17Strict := by
  exact zeroGapProtocolSound_of_check reducedLog17Strict (by decide)

/-- `batch64Log22Nist64` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (nist64) | Mixed F_{p^5}+F_{p^6} | 256b digest -/
def batch64Log22Nist64 : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 64, cNum := 201, cDen := 100, logW := 22, logupDenom := 1900000
  , extGkr := 5, extPcs := 6, digestBits := 256, qramModel := .nistMaxDepth64Qram 88
  , sc9T := 99, sc5T := 74, sc3T := 57, sc2GkrT := 47, sc2PcsT := 1, logupT := 45095, batchT := 1, finalVars := 7
  , rounds :=
      [ { domBaseLog2 := 24, cosetCount := 127, baseRateLog2 := 2, sqrtRCeil := 23, foldK := 7, bchksM := 4, foldTs := [124032, 87704, 62016, 43852, 31008, 21926, 15504], shiftT := 0, oodSamples := 0, tEff := 1292772, kBranches := 1, pPow := 200, queries := 27 }
      , { domBaseLog2 := 21, cosetCount := 127, baseRateLog2 := 6, sqrtRCeil := 91, foldK := 4, bchksM := 4, foldTs := [348901, 246711, 174451, 123356], shiftT := 348901, oodSamples := 2, tEff := 397255, kBranches := 1, pPow := 200, queries := 19 }
      , { domBaseLog2 := 20, cosetCount := 127, baseRateLog2 := 9, sqrtRCeil := 255, foldK := 4, bchksM := 4, foldTs := [1168104, 825974, 584052, 412987], shiftT := 1168104, oodSamples := 2, tEff := 1047516, kBranches := 1, pPow := 200, queries := 15 }
      ]
  }

theorem batch64Log22Nist64_zerogap_sound :
    zeroGapProtocolSound batch64Log22Nist64 := by
  exact zeroGapProtocolSound_of_check batch64Log22Nist64 (by decide)

/-- `batch64Log22Strict` | Strict-QROM 10-Part Zero-Gap Explicit BCHKS25 (pq100-strict) | Mixed F_{p^6}+F_{p^7} | 256b digest -/
def batch64Log22Strict : ZeroGapProtocolSpec :=
  { workBits := 100, depthCapBits := 100, cNum := 201, cDen := 100, logW := 22, logupDenom := 1900000
  , extGkr := 6, extPcs := 7, digestBits := 256, qramModel := .memoryBounded56
  , sc9T := 558, sc5T := 416, sc3T := 322, sc2GkrT := 263, sc2PcsT := 1, logupT := 256097, batchT := 1, finalVars := 7
  , rounds :=
      [ { domBaseLog2 := 24, cosetCount := 64, baseRateLog2 := 2, sqrtRCeil := 16, foldK := 6, bchksM := 5, foldTs := [488942, 345735, 244471, 172868, 122236, 86434], shiftT := 0, oodSamples := 0, tEff := 11010947, kBranches := 16, pPow := 12, queries := 39 }
      , { domBaseLog2 := 21, cosetCount := 64, baseRateLog2 := 5, sqrtRCeil := 46, foldK := 3, bchksM := 5, foldTs := [829040, 586220, 414520], shiftT := 829040, oodSamples := 2, tEff := 13037518, kBranches := 16, pPow := 12, queries := 28 }
      , { domBaseLog2 := 20, cosetCount := 127, baseRateLog2 := 7, sqrtRCeil := 128, foldK := 3, bchksM := 4, foldTs := [2349981, 1661688, 1174991], shiftT := 2349981, oodSamples := 2, tEff := 13095119, kBranches := 16, pPow := 12, queries := 22 }
      , { domBaseLog2 := 19, cosetCount := 127, baseRateLog2 := 9, sqrtRCeil := 255, foldK := 3, bchksM := 6, foldTs := [11762414, 8317283, 5881207], shiftT := 11762414, oodSamples := 2, tEff := 15245687, kBranches := 16, pPow := 12, queries := 19 }
      ]
  }

theorem batch64Log22Strict_zerogap_sound :
    zeroGapProtocolSound batch64Log22Strict := by
  exact zeroGapProtocolSound_of_check batch64Log22Strict (by decide)

end Bip32PqLean.GeneratedCert
