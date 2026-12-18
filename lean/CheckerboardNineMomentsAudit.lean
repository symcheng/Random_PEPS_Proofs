import PEPSProofs.CheckerboardNineMoments
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.angular_integral
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_integral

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_integral, ``PEPSProofs.ReadoutBorn.gaussianWishartAngular_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_integral, ``PEPSProofs.ReadoutBorn.measurable_gaussianWishartAngular),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_eq)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for degree ten polynomial integrated under the Gaussian law"
