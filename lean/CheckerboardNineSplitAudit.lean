import PEPSProofs.CheckerboardNineSplit
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.density_cs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_cs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.core_cs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_cs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_exterior
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.split_term
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.density_cs, ``PEPSProofs.ReadoutBorn.readout_nearHalf_leafHolder),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_cs, ``PEPSProofs.ReadoutBorn.CheckerboardNine.density_cs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_cs, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_cs, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.core_cs, ``PEPSProofs.ReadoutBorn.CheckerboardNine.density_cs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.core_cs, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_cs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.core_cs, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_cs, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_cs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_exterior, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_congr_off),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.split_term, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_mul_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.split_term),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.core_cs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_cs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound, ``PEPSProofs.ReadoutBorn.gaussianGraph_lintegral_mul_exterior_interior),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound, ``PEPSProofs.ReadoutBorn.sharpRootActivity_agree)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 core and leaf inverse powers"
