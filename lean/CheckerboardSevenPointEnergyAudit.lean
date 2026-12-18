import PEPSProofs.CheckerboardSevenPointEnergy
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rows_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.scale_sq
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.normalized_point
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_dim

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.pointRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.pointArray),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scale_sq, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scale_sq, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.normalized_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.normalized_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.scale_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_dim, ``PEPSProofs.ReadoutBorn.SevenBoundary.RowList),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_dim, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_dim, ``Fintype.card_prod)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the normalized singleton energy and actual row count"
