import PEPSProofs.CheckerboardSevenOpenRatio
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.kernel_inside
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_inside, ``PEPSProofs.FrontierFive.Cut.cutAmplitude_congr),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_inside),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy, ``PEPSProofs.ReadoutBorn.readoutCut_inside_integral_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.test_product),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns, ``PEPSProofs.ReadoutBorn.SevenBoundary.fixed_exterior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns, ``PEPSProofs.ReadoutBorn.SevenBoundary.conditional_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns, ``PEPSProofs.ReadoutBorn.readoutCutIso_symm_outside),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns, ``ENNReal.ofReal_inv_le),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns, ``ENNReal.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns, ``ENNReal.zero_rpow_of_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for conditional graph ratio, including the zero numerator and sharp measurement cases"
