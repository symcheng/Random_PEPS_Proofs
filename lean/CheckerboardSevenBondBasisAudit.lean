import PEPSProofs.CheckerboardSevenBondBasis
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.bondIndex_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_hermitian
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.bond_resolution
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_pair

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondIndex_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondIndex_zero, ``Equiv.swap_apply_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondIndex_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_zero, ``PEPSProofs.FrontierTracelessBasis.identityDirection),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_hermitian, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_hermitian, ``PEPSProofs.FrontierTracelessBasis.fullObservable_hermitian),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_trace, ``PEPSProofs.FrontierTracelessBasis.fullObservable_pair_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondKernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bond_resolution, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bond_resolution, ``PEPSProofs.FrontierTracelessBasis.fullBasis),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bond_resolution, ``OrthonormalBasis.sum_inner_mul_inner),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.bond_resolution, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bond_resolution),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondKernel)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Hermitian bond basis and transposed endpoint resolution"
