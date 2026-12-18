import PEPSProofs.CheckerboardNineFourth
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_contacts
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_inactive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.trace_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_path
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_single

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_mul_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_contacts, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_contacts, ``PEPSProofs.ReadoutBorn.CheckerboardNine.contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_inactive, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_le, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_le, ``PEPSProofs.ReadoutBorn.contraction_empty_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_le, ``ENNReal.ofReal_inv_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_path, ``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_path, ``PEPSProofs.ReadoutBorn.nativeSeed_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_single, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_single, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.degree_contacts)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 composition and initial path"
