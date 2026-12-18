import PEPSProofs.CheckerboardSevenBondTorusPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.peeled_degree_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDual_mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.peeled_degree_pos, ``PEPSProofs.ReadoutBorn.RootedPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.peeled_degree_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.peeled_degree_pos, ``Finset.mem_erase),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDual_mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDual),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDual_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_mono, ``Real.exp_le_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_mono, ``pow_le_pow_of_le_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oneRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_price, ``Nat.le_div_iff_mul_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_price, ``pow_le_pow_right₀),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.peeled_degree_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_opening),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.holderBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Remove the opening and express the conditional moment bound on the original torus."
