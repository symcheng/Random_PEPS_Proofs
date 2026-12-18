import PEPSProofs.CheckerboardSevenBondRows
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_pairwiseDisjoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit, ``Finset.sum_eq_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_relabel, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_relabel, ``PEPSProofs.ReadoutBorn.wickEightOrbit_eq_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_relabel, ``PEPSProofs.ReadoutBorn.mem_wickEightOrbit_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel, ``Finset.sum_equiv),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel, ``PEPSProofs.ReadoutBorn.wickEightSpinStates_conj_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel, ``PEPSProofs.ReadoutBorn.wickSpinLength_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff, ``PEPSProofs.ReadoutBorn.wickEightSixRepresentative_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff, ``PEPSProofs.ReadoutBorn.wickEightOrbit_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff, ``PEPSProofs.ReadoutBorn.mem_wickEightOrbit_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_union),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_pairwiseDisjoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``Finset.sum_biUnion),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.mem_wickEightOrbit_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped, ``PEPSProofs.ReadoutBorn.wickSpinLength_conj)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Two-color marked rows on the certified partition into 148 child and parent orbits."
