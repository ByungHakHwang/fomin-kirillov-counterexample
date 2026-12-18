import Lean

/-!
# The command `#assert_std_axioms`

`#assert_std_axioms c` fails unless the constant `c` depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`, as computed by `Lean.collectAxioms`. Proofs by
`native_decide` (which add an axiom `Lean.ofReduceBool`) and `sorry` (`sorryAx`) fail it.

`Lean.collectAxioms` reads the axioms of imported declarations from the compiled `.olean` files.
For a check that recomputes everything in the kernel, run `lake env leanchecker --fresh FKNonneg`.
-/

open Lean Elab Command

/-- Fail unless `id` depends only on `propext`, `Classical.choice`, `Quot.sound`. -/
elab "#assert_std_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| Lean.collectAxioms n
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.toList.filter (fun a => !allowed.contains a)
  if bad.isEmpty then
    logInfo m!"{n}: {axs.toList}"
  else
    throwError m!"{n} depends on non-standard axioms {bad}"
