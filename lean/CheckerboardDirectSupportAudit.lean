import PEPSProofs.CheckerboardDirectHolder
import PEPSProofs.CheckerboardDirectSupport
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_rpow
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.weighted_second
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.holder_le_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.holder
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.cancellation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.deletion_power
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.support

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_rpow, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weighted_second, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weighted_second, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_congr_off),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weighted_second, ``PEPSProofs.ReadoutBorn.gaussianGraph_lintegral_mul_exterior_interior),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weighted_second, ``PEPSProofs.ReadoutBorn.sharpRootActivity_agree),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.holder, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.holder_le_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.holder_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weighted_second),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.holder_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.holder_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.cancellation),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq, ``PEPSProofs.ReadoutBorn.contraction_empty_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq, ``PEPSProofs.ReadoutBorn.componentExterior_compl_eq_closedSupport),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.deletion_power, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.costs),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.holder),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.deletion_power)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for direct binary contributions under the actual exterior law"
