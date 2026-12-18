import PEPSProofs.CheckerboardSevenSpliceRelease
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_nonzero
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.moment_smul
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.moment_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_nonzero, ``PEPSProofs.ReadoutBorn.SevenBoundary.positive_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_nonzero, ``PEPSProofs.ReadoutBorn.SevenBoundary.columnMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_smul, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_cost, ``norm_smul_inv_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_cost, ``ENNReal.top_mul)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for a radius separated from a potentially infinite residual moment"
