import PEPSProofs.CheckerboardSevenBondMobius
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_mobius
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_mobius
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slot
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_bijective
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.flags_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_eq, ``Finset.sum_fiberwise_eq_sum_filter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_mobius, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_mobius, ``PEPSProofs.AmplitudeFinitePowers.patchCoeff_eq_of_expansion),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_mobius, ``Complex.ext),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_mobius, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_mobius),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_mobius, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slot, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slot, ``PEPSProofs.ReadoutBorn.wickEightReplicaIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_bijective, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_bijective, ``Fintype.bijective_iff_injective_and_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags_empty, ``Finset.eq_empty_iff_forall_notMem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_bijective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full, ``Equiv.sum_comp)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Recover each marked sector by the Boolean transform of free pair subsets."
