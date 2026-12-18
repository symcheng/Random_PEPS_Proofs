import PEPSProofs.CheckerboardSevenFanGift
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_absorb
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.draws_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.absorb_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.absorb_sum
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.absorb_trace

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_absorb, ``PEPSProofs.ReadoutBorn.SevenBoundary.absorb),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_absorb, ``Measurable.of_eval),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.draws_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.draws_gram, ``PEPSProofs.gaussianProbeMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.absorb),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_entry, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_sum, ``PEPSProofs.ReadoutBorn.SevenBoundary.paired),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_sum, ``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_sum, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_trace, ``PEPSProofs.gaussianProbeTrace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_trace, ``Matrix.trace_mul_comm)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for a purified black recipient under the exact dimer normalization"
