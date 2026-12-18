import PEPSProofs.CheckerboardNineDimerBeta
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.gamma_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.radial_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.beta_cancel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.gamma_fourth, ``PEPSProofs.ReadoutBorn.denseBath_bornGammaMeanMoment_neg_nat),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.radial_fourth, ``PEPSProofs.ReadoutBorn.gaussianWishartRadial_rpow_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.beta_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gamma_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gamma_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.CheckerboardNine.beta_cancel),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.CheckerboardNine.radial_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius_rpow_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.gaussianWishartAngular_inverse_nat_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for fourth inverse moments of Gaussian dimers"
