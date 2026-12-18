import PEPSProofs.CheckerboardEightAngular
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.rescale
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.angle_moment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.poly_integral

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rescale, ``PEPSProofs.ReadoutBorn.CheckerboardNine.polynomial_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rescale, ``PEPSProofs.ReadoutBorn.CheckerboardEight.coeffEight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.angle_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.angle_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_integral, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rescale),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_integral, ``PEPSProofs.ReadoutBorn.CheckerboardEight.angle_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_integral, ``MeasureTheory.integral_finsetSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_integral, ``MeasureTheory.integrable_finsetSum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 polynomial moment from the normalized partition sums"
