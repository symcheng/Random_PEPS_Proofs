import PEPSProofs.CheckerboardSevenFanPending
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_part
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_weight
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_slice
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.hold_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.hold_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.hold_split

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm, ``Equiv.prodProdProdComm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_part, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_part, ``PEPSProofs.ReadoutBorn.SevenBoundary.part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_weight, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_weight, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_weight, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_slice, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_slice, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_slice, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_measurable, ``Finset.measurable_fun_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_slice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for all previously delivered directions as one joint purification"
