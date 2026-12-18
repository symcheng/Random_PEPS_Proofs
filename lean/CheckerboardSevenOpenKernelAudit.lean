import PEPSProofs.CheckerboardSevenOpenKernel
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_component
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.vector_linear
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_integral
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.inactive_bound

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.vector),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.live),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_component, ``Finset.measurable_fun_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_component),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vector_linear, ``PEPSProofs.ReadoutBorn.SevenBoundary.linearColumns),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vector_linear, ``PEPSProofs.ReadoutBorn.SevenBoundary.vector),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.tagged_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.vector_linear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_integral, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.tagged_sum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for purified input contraction and column reduction"
