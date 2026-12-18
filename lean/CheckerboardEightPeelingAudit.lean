import PEPSProofs.CheckerboardEightPeeling
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.choices_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.tagged_row
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.initial
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.peel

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.choices_iff, ``PEPSProofs.ReadoutBorn.CheckerboardEight.choices),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tagged_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.predecessor),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tagged_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.choices_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.initial, ``PEPSProofs.ReadoutBorn.CheckerboardEight.root),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.initial, ``PEPSProofs.ReadoutBorn.wickSpinStates_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.initial),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.tagged_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.supportSpinSum_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.supportEdgeProduct_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.site_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.peel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_comm)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for checkerboard degree and opposite-color predecessors in the full rooted order"
