import Toolkit.AxiomAudit
import Toolkit.TranscriptFraming
import Toolkit.WideScalarBias
import Toolkit.P521OrderPrimeCert

/-!
# Crypto-Improvements Reusable Pure-Lean 4 Toolkit (`Toolkit`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice` reusable primitives
extracted from `Roasbeef/libp521`, `BlockstreamResearch/calla`, `shrinks`, and `bark-shield`.

Compile-time axiom audit below enforces:
- Constructive `[propext, Quot.sound]` (zero `Classical.choice`) on `WideScalarBias` & `P521OrderPrimeCert`
- Standard `[propext, Classical.choice, Quot.sound]` on `TranscriptFraming`
at `lake build` time.
-/

open Lean Elab Command in
run_cmd do
  Toolkit.AxiomAudit.assertConstructiveAxioms [
    ``Toolkit.WideScalarBias.residue_hits,
    ``Toolkit.WideScalarBias.wide_tv_exact,
    ``Toolkit.WideScalarBias.curve_wide_draw_tv_bounds,
    ``Toolkit.P521OrderPrimeCert.isPrime_dvd_mul,
    ``Toolkit.P521OrderPrimeCert.isPrime_of_smallPrimeOk,
    ``Toolkit.P521OrderPrimeCert.powModGo_eq,
    ``Toolkit.P521OrderPrimeCert.prime_of_lucasPowOk,
    ``Toolkit.P521OrderPrimeCert.p521_n_prime
  ]
  Toolkit.AxiomAudit.assertStandardAxioms [
    ``Toolkit.TranscriptFraming.num_be,
    ``Toolkit.TranscriptFraming.drop_frame,
    ``Toolkit.TranscriptFraming.frames_inj,
    ``Toolkit.TranscriptFraming.domain_inj,
    ``Toolkit.TranscriptFraming.query_inj
  ]

#print axioms Toolkit.TranscriptFraming.domain_inj
#print axioms Toolkit.TranscriptFraming.query_inj
#print axioms Toolkit.WideScalarBias.wide_tv_exact
#print axioms Toolkit.WideScalarBias.curve_wide_draw_tv_bounds
#print axioms Toolkit.P521OrderPrimeCert.prime_of_lucasPowOk
#print axioms Toolkit.P521OrderPrimeCert.p521_n_prime
