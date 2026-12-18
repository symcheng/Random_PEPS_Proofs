import PEPSProofs.CheckerboardSevenOpenPairing
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.purified_quotient
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.trace_ne_of_deleted
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.fixed_exterior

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.purified_quotient, ``PEPSProofs.ReadoutBorn.cutState_closed_boundary_submatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.purified_quotient, ``PEPSProofs.ReadoutBorn.exists_closedCut_purified_pairing),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.purified_quotient, ``PEPSProofs.ReadoutBorn.seedCut_nativeRatio_cutState),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.purified_quotient, ``PEPSProofs.FrontierFive.Cut.cutAmplitude_congr),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.trace_ne_of_deleted, ``PEPSProofs.ReadoutBorn.seedCut_partialContraction_inactive),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.trace_ne_of_deleted, ``PEPSProofs.FrontierFive.Cut.cutAmplitude_congr),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fixed_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.purified_quotient),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fixed_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.trace_ne_of_deleted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fixed_exterior, ``PEPSProofs.ReadoutBorn.contraction_eq_partialContraction),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fixed_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_energy)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for original contraction quotient for a fixed exterior and arbitrary refreshed graph"
