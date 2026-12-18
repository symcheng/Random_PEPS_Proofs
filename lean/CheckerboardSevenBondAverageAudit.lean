import PEPSProofs.CheckerboardSevenBondAverage
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exp_average
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.average_mass
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_extent
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_estimate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.direction_mass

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exp_average, ``convexOn_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exp_average, ``ConvexOn.map_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.average_mass, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exp_average),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.average_mass, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_extent, ``Nat.mod_lt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_extent, ``Nat.div_add_mod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_extent, ``Nat.div_le_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_estimate, ``mul_le_mul_of_nonneg_right),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_estimate, ``mul_le_mul_of_nonneg_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_le_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_extent),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_estimate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.direction_mass, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.average_mass),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.direction_mass, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.direction_mass, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.translated_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.direction_mass, ``Real.rpow_def_of_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Translation averaging by convexity with a seam cost of at most 125 times the kernel budget per unit size over L."
