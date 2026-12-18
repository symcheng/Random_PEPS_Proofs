import PEPSProofs.CheckerboardSevenBondLogPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_degree
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.liftLog
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.log_all_sites
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.black_root_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.log_without_root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.log_floors
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_degree, ``Finset.card_sdiff_add_card_inter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_degree, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftLog, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftLog, ``Real.log_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftLog, ``Real.log_pow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_all_sites, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_all_sites, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_all_sites, ``Real.log_prod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.black_root_log, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.black_root_log, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDual),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_without_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.black_root_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_without_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_all_sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_without_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_without_root, ``Finset.mul_prod_erase),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_floors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_floors, ``Nat.div_mul_le_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_without_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.log_floors),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter, ``Real.rpow_def_of_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for degree, boundary, root and torus seam costs"
