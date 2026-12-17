import Lean

/-!
# Compile-Time Axiom Audit Gate (`Toolkit.AxiomAudit`)

Extracted from `Roasbeef/libp521`'s compile-time metaprogramming pattern (`lean/Group.lean`,
`lean-vcv/Security.lean`, `lean-goose/Audit.lean`) and hardened with `CALLA` / `bark-shield`
rules (`scripts/check.sh`, `AxiomCheck.lean`).

Unlike `#print axioms` alone (which succeeds during `lake build` and requires an external log
parser), `assertStandardAxioms` / `assertConstructiveAxioms` fail `lake build` immediately if
any audited declaration transitively depends on `sorryAx`, `Lean.ofReduceBool` (`native_decide`),
`Lean.trustCompiler`, or any custom project axiom.

Usage inside any Lean 4 module:
```lean
import Toolkit.AxiomAudit

open Lean Elab Command in
run_cmd Toolkit.AxiomAudit.assertStandardAxioms [
  ``MyModule.my_theorem_1,
  ``MyModule.my_theorem_2
]
```
-/

namespace Toolkit.AxiomAudit

open Lean Elab Command

/-- Standard Lean 4 foundational axioms permitted for classical cryptographic proofs. -/
def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Constructive axioms (no `Classical.choice`) for computable / kernel-verified cores. -/
def constructiveAxioms : List Name :=
  [``propext, ``Quot.sound]

/-- Fail elaboration (`lake build`) if any declaration in `names` depends on an axiom outside `allowed`. -/
def assertAxiomsIn (allowed : List Name) (names : List Name) : CommandElabM Unit := do
  if names.isEmpty then
    throwError "AxiomAudit: empty declaration list"
  for name in names do
    let env ← getEnv
    unless env.contains name do
      throwError "AxiomAudit: unknown declaration `{name}`"
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "AxiomAudit: `{name}` depends on forbidden axioms: {extra.toList}"

/-- Enforce standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); bans `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms. -/
def assertStandardAxioms (names : List Name) : CommandElabM Unit :=
  assertAxiomsIn standardAxioms names

/-- Enforce constructive axioms only (`propext`, `Quot.sound` — also bans `Classical.choice`). -/
def assertConstructiveAxioms (names : List Name) : CommandElabM Unit :=
  assertAxiomsIn constructiveAxioms names

end Toolkit.AxiomAudit
