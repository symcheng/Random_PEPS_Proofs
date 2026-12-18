import PEPSProofs.CheckerboardJointComplexity
import Lean

#print axioms PEPSProofs.ReadoutBorn.checkerboardScale_bounds
#print axioms PEPSProofs.ReadoutBorn.checkerboard_logFactor_pos
#print axioms PEPSProofs.ReadoutBorn.checkerboard_radius_log
#print axioms PEPSProofs.ReadoutBorn.checkerboard_real_power
#print axioms PEPSProofs.ReadoutBorn.checkerboard_two_costs
#print axioms PEPSProofs.ReadoutBorn.checkerboard_runConstant_pos
#print axioms PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost
#print axioms PEPSProofs.ReadoutBorn.checkerboard_paper_at
#print axioms PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.checkerboardScale_bounds,
    ``PEPSProofs.ReadoutBorn.checkerboard_logFactor_pos,
    ``PEPSProofs.ReadoutBorn.checkerboard_radius_log,
    ``PEPSProofs.ReadoutBorn.checkerboard_real_power,
    ``PEPSProofs.ReadoutBorn.checkerboard_two_costs,
    ``PEPSProofs.ReadoutBorn.checkerboard_runConstant_pos,
    ``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost,
    ``PEPSProofs.ReadoutBorn.checkerboard_paper_at,
    ``PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.checkerboardScale_bounds, ``PEPSProofs.ReadoutBorn.checkerboardScale),
    (``PEPSProofs.ReadoutBorn.checkerboard_logFactor_pos, ``PEPSProofs.ReadoutBorn.checkerboardLogFactor),
    (``PEPSProofs.ReadoutBorn.checkerboard_logFactor_pos, ``PEPSProofs.prefixRadiusFactor),
    (``PEPSProofs.ReadoutBorn.checkerboard_radius_log, ``PEPSProofs.ReadoutBorn.checkerboardScale_bounds),
    (``PEPSProofs.ReadoutBorn.checkerboard_radius_log, ``PEPSProofs.ReadoutBorn.sharpSparseSamplingRadius_le_log),
    (``PEPSProofs.ReadoutBorn.checkerboard_radius_log, ``PEPSProofs.ReadoutBorn.checkerboardLogFactor),
    (``PEPSProofs.ReadoutBorn.checkerboard_radius_log, ``Real.log_mul),
    (``PEPSProofs.ReadoutBorn.checkerboard_real_power, ``Real.rpow_le_rpow_of_exponent_le),
    (``PEPSProofs.ReadoutBorn.checkerboard_real_power, ``Nat.le_ceil),
    (``PEPSProofs.ReadoutBorn.checkerboard_real_power, ``Real.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.checkerboard_two_costs, ``pow_le_pow_right₀),
    (``PEPSProofs.ReadoutBorn.checkerboard_two_costs, ``mul_le_mul),
    (``PEPSProofs.ReadoutBorn.checkerboard_runConstant_pos, ``PEPSProofs.ReadoutBorn.checkerboardRunConstant),
    (``PEPSProofs.ReadoutBorn.checkerboard_runConstant_pos, ``PEPSProofs.prefixRadiusFactor),
    (``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost, ``PEPSProofs.ReadoutBorn.denseBathBasisRowsCount),
    (``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost, ``PEPSProofs.ReadoutBorn.checkerboardScale_bounds),
    (``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost, ``PEPSProofs.ReadoutBorn.checkerboard_real_power),
    (``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost, ``PEPSProofs.ReadoutBorn.checkerboard_two_costs),
    (``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost, ``PEPSProofs.ReadoutBorn.checkerboardDegree),
    (``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost, ``PEPSProofs.ReadoutBorn.checkerboardRunConstant),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperAt, ``TNLean.PEPS.torusGraph),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperAt, ``PEPSProofs.ReadoutBorn.checkerboardStoppedBorn),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperAt, ``PEPSProofs.ReadoutBorn.denseBathOrderedBasisHistoryMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperAt, ``PEPSProofs.ReadoutBorn.CheckerboardAdaptiveProtocol.countedRun),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperAt, ``PEPSProofs.ReadoutBorn.countedCheckerboardTranscriptInBasis),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperAt, ``PEPSProofs.ReadoutBorn.checkerboardScale),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_at, ``PEPSProofs.ReadoutBorn.CheckerboardJointGuarantee),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_at, ``PEPSProofs.ReadoutBorn.checkerboard_radius_log),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_at, ``PEPSProofs.ReadoutBorn.checkerboard_polynomial_cost),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_at, ``PEPSProofs.ReadoutBorn.CheckerboardPaperAt),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_at, ``Fintype.card_le_of_embedding),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperStatement, ``PEPSProofs.ReadoutBorn.CheckerboardPaperAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardPaperStatement, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint, ``PEPSProofs.ReadoutBorn.CheckerboardPaperStatement),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint, ``PEPSProofs.ReadoutBorn.checkerboard_paper_at),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint, ``PEPSProofs.ReadoutBorn.checkerboard_logFactor_pos),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint, ``PEPSProofs.ReadoutBorn.checkerboard_runConstant_pos),
    (``PEPSProofs.ReadoutBorn.checkerboard_paper_of_joint, ``PEPSProofs.ReadoutBorn.checkerboardDegree)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the manuscript radius, integer cost degree and both transcripts"
