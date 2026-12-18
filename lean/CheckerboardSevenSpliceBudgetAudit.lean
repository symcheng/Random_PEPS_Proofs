import PEPSProofs.CheckerboardSevenSpliceBudget
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mem_earlier
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.earlier_card
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.denominator_powers
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.powers_union
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_add
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mem_earlier, ``PEPSProofs.ReadoutBorn.SevenBoundary.earlier),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mem_earlier, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mem_earlier, ``PEPSProofs.FrontierFive.Cut.exposedEndpoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.earlier_card, ``PEPSProofs.ReadoutBorn.SevenBoundary.earlierEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.earlier_card, ``Fintype.card_congr),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.denominator_powers, ``PEPSProofs.ReadoutBorn.SevenBoundary.denominator),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.denominator_powers, ``PEPSProofs.ReadoutBorn.SevenBoundary.earlier_card),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.denominator_powers, ``PEPSProofs.ReadoutBorn.SevenBoundary.internal_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.middle_card),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_add, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_add, ``Real.sqrt_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_add),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers_union)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for normalization of the actual earlier-closed column"
