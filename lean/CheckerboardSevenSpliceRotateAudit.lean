import PEPSProofs.CheckerboardSevenSpliceRotate
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sum_twist
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.prod_twist
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.physical_away
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_twist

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_twist, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_twist, ``Finset.mul_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.prod_twist, ``Finset.mul_prod_erase),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.prod_twist, ``Finset.sum_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.physical_away, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowSlot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.prod_twist),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.physical_swivel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.wire_on),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.wire_off),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.wire_away),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.physical_away),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_off),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_twist),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_twist, ``PEPSProofs.ReadoutBorn.SevenBoundary.leg_twist),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_twist, ``TNLean.PEPS.graphOpenRegionNetwork_eq_sum_internal)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the site rotation through the TNLean contraction and its internal sum"
