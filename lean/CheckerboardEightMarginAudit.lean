import PEPSProofs.CheckerboardEightMargin
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.log_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.area_margin
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.margin
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.law_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.law_decay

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_bounds, ``Real.log_le_sub_one_of_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_margin, ``PEPSProofs.ReadoutBorn.CheckerboardEight.log_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_margin, ``PEPSProofs.ReadoutBorn.CheckerboardEight.area),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_margin, ``PEPSProofs.ReadoutBorn.CheckerboardEight.overhead),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.margin, ``PEPSProofs.ReadoutBorn.CheckerboardEight.area_margin),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.margin, ``PEPSProofs.ReadoutBorn.torusSupport_boundary_le_twice_card_add_two),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.margin, ``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_log, ``Real.log_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_log, ``Real.log_div),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_log, ``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_log, ``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_log, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lawMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_log, ``PEPSProofs.ReadoutBorn.CheckerboardEight.exponent),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_decay, ``PEPSProofs.ReadoutBorn.CheckerboardEight.law_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_decay, ``PEPSProofs.ReadoutBorn.CheckerboardEight.log_mixture),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.law_decay, ``PEPSProofs.ReadoutBorn.CheckerboardEight.margin)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: transfer the two polygon logarithms and absorb all losses."
