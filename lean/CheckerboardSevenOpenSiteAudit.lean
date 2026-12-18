import PEPSProofs.CheckerboardSevenOpenSite
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.siteCoeff_support
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.site_expand
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.residual_eq
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.coefficient_support
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteCoeff_support, ``PEPSProofs.ReadoutBorn.SevenBoundary.siteCoeff),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteCoeff_support, ``PEPSProofs.ReadoutBorn.SevenBoundary.indexTag),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.site_expand, ``PEPSProofs.ReadoutBorn.SevenBoundary.siteCoeff),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.site_expand, ``QICLean.HaarProjection.coordinate_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.site_expand, ``PEPSProofs.splitFreshVertex_symm_root),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.residual_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.residual),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.residual_eq, ``PEPSProofs.splitFreshVertex_symm_off_root),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.coefficient_support, ``PEPSProofs.ReadoutBorn.SevenBoundary.coefficient),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.coefficient_support, ``PEPSProofs.ReadoutBorn.SevenBoundary.siteCoeff_support),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand, ``PEPSProofs.ReadoutBorn.SevenBoundary.coefficient),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand, ``PEPSProofs.ReadoutBorn.SevenBoundary.site_expand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand, ``PEPSProofs.ReadoutBorn.SevenBoundary.residual_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand, ``Finset.mul_prod_erase)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for active coordinate support and exact Gaussian expansion"
