import PEPSProofs.CheckerboardSevenBondWitness
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Encounter.shrink
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_or_encounter
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.white_terminal
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Encounter.shrink, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Encounter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Encounter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sensitive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Encounter.shrink),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_reached),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_or_encounter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Route.extend),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_terminal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_terminal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_terminal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteOutside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_terminal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fits_or_encounter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_or_encounter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the necessary witness and size of a remaining segment."
