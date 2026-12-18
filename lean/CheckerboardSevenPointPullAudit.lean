import PEPSProofs.CheckerboardSevenPointPull
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slots_coord
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slots_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_moment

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_coord, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowSlots),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_coord, ``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_coord),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_coord, ``PEPSProofs.ReadoutBorn.SevenBoundary.pointArray),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.slots_coord),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.rawRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.rawRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_measurable, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.numberRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.normalized_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.slots_energy)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the independent row matrix and the active point moment under the actual graph law"
