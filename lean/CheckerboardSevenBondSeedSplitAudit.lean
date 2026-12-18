import PEPSProofs.CheckerboardSevenBondSeedSplit
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_ratio_mul
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_measurable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_exterior
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.append_seed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_ratio_mul, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_ratio_mul, ``PEPSProofs.ReadoutBorn.deletionForwardRatio),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_measurable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_measurable, ``PEPSProofs.ReadoutBorn.deletionForwardRatio_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_exterior, ``PEPSProofs.ReadoutBorn.deletionForwardRatio_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_ratio_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append, ``PEPSProofs.ReadoutBorn.readoutCut_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append, ``PEPSProofs.ReadoutBorn.readoutCut_bound_of_all_exterior_weights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.append_seed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.CutPair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.append_seed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.append_seed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty, ``PEPSProofs.ReadoutBorn.deletionForwardRatio)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit composition of two genuine sharp Gaussian cuts and the empty remainder."
