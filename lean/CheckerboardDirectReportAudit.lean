import PEPSProofs.CheckerboardDirectReport
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_weight
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_normalize
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.binary_tv
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.power_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_fractional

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_weight, ``PEPSProofs.ReadoutBorn.history_appendHistory),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_weight, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_normalize, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_normalize, ``PEPSProofs.ReadoutBorn.sum_conditionalReport),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.binary_tv),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_normalize),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior, ``PEPSProofs.ReadoutBorn.sharp_binary_weighted_conditionalReport_difference),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior, ``PEPSProofs.ReadoutBorn.contraction_determinant_eq_exterior_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior, ``PEPSProofs.ReadoutBorn.exteriorActivity_eq_resummedActivity),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior, ``PEPSProofs.ReadoutBorn.resummedActivity_abs_over_denominator_le_sharp),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_fractional, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_fractional, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_fractional, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.power_sum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for binary frozen histories and the direct determinant error"
