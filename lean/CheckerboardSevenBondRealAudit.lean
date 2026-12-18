import PEPSProofs.CheckerboardSevenBondReal
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.change_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.factor_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_real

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_hermitian),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondKernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.change_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.change_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.localChange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.change_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.reversePairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_conj, ``PEPSProofs.ReadoutBorn.weightedGram),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.reversePairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.change_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_conj, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.unitCoeff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_real, ``Complex.conj_eq_iff_re)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Real coefficients before the ordinary fourth power in the marked expansion."
