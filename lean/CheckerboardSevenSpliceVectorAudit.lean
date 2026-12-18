import PEPSProofs.CheckerboardSevenSpliceVector
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.emission_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.emission_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.emission_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_entry, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_energy, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_measurable, ``PiLp.continuous_toLp),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.expose),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm, ``EuclideanSpace.norm_sq_eq)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for unnormalized block outputs with correlated spectators"
