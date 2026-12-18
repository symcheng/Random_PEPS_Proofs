import PEPSProofs.CheckerboardSevenSpliceRefresh
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.patch_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.patch_in
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.patch_out
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_depends
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.launch_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.kernel_union_moment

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.patchRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_preserving, ``PEPSProofs.ReadoutBorn.readoutCutIso_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_preserving, ``MeasureTheory.MeasurePreserving.prod),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_in, ``PEPSProofs.ReadoutBorn.SevenBoundary.patchRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_in, ``PEPSProofs.ReadoutBorn.readoutCutIso_symm_inside),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_out, ``PEPSProofs.ReadoutBorn.SevenBoundary.patchRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_out, ``PEPSProofs.ReadoutBorn.readoutCutIso_symm_outside),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_depends, ``PEPSProofs.ReadoutBorn.SevenBoundary.net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_depends, ``PEPSProofs.GaugeGrouping.graphOpenRegionNetwork_congr_site),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.launch_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.launch_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.launch_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_depends),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.patch_in),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.patch_out),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.patch_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment, ``MeasureTheory.lintegral_prod),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_union_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_union_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for independent sender and residual graph with every Gaussian law retained"
