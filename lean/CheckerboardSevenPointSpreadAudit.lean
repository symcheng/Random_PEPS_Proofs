import PEPSProofs.CheckerboardSevenPointSpread
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spread_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.plug_again
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spread_card
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.blockCost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_again, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.Distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug_again),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct, ``TNLean.PEPS.regionJoiningEdge_boundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_card, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_card, ``Fintype.card_congr),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.start),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.Distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the combined label register and its injectivity before taking a Gaussian marginal"
