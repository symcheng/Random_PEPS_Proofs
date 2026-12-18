import PEPSProofs.CheckerboardNineDimerSmall
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.beta_fifteen
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_integral
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.angle_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.small_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.beta_fifteen),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_integral, ``PEPSProofs.ReadoutBorn.gaussianWishartAngular_inverse_nat_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_integral, ``PEPSProofs.ReadoutBorn.gaussianWishartAngular_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angle_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_majorant),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angle_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angle_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angle_fourth, ``PEPSProofs.ReadoutBorn.gaussianWishartAngular_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius_rpow_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.radial_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gamma_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angle_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.small_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.poly_checked)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the two small Gaussian dimer shapes"
