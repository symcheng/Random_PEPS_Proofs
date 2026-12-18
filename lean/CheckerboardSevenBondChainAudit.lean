import PEPSProofs.CheckerboardSevenBondChain
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_by_average
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_weighted
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.follows_cons
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.extend_column
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.open_path
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_chain
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_family
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.realizable_sum

open Lean Elab Command

-- Check the transitive axioms of public project theorems, including imported proof terms.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants do
    if (`PEPSProofs).isPrefixOf name then
      if let .thmInfo _ := info then
        let axioms ← Lean.collectAxioms name
        let extra := axioms.filter (fun axiomName ↦ !standard.contains axiomName)
        unless extra.isEmpty do
          throwError m!"{name} uses nonstandard axioms: {extra}"
        count := count + 1
  unless count > 0 do
    throwError "No PEPSProofs theorems found"
  logInfo m!"Checked axioms for {count} PEPSProofs theorem declarations"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_by_average, ``Finset.exists_max_image),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_weighted, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_by_average),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_weighted, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.follows_cons, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.follows),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.extend_column, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Transfer.step),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.extend_column, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Transfer.zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.extend_column, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.runValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.extend_column, ``Real.exp_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.open_path, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_weighted),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.open_path, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.extend_column),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.open_path, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.follows_cons),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.open_path, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Transfer.cap),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_chain, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.open_path),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_chain, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.choose_weighted),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_chain, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Realizable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_family, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Realizable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_family, ``Function.update),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_family, ``Real.exp_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realizable_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Realizable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realizable_sum, ``Finset.card_le_one)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the end-weight transfer and finite weighted choice on overlapping strips"
