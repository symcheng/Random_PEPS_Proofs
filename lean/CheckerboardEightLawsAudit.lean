import PEPSProofs.CheckerboardEightLaws
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.exponents
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.bias_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.law_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.law_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.log_mixture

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.exponents, ``PEPSProofs.ReadoutBorn.CheckerboardEight.exponent),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.bias_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardEight.bias),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.bias_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.site_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.bias_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.envelope_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum, ``PEPSProofs.ReadoutBorn.sum_geometricMean_le_of_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.law_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.envelope_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.exponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.law_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_mixture, ``PEPSProofs.ReadoutBorn.CheckerboardEight.law_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_mixture, ``Real.exp_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_mixture, ``Real.rpow_def_of_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: interpolation of the four support laws."
