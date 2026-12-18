import PEPSProofs.CheckerboardSevenBondLaws
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.law_weights
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.lawSeam_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.envelope_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.polygon_total
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.law_total
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_weights, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawSeam_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawSeam),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.envelope_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.envelope_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.envelope),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygon_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonSeriesBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygon_total, ``PEPSProofs.ReadoutBorn.readoutEight_polygonMass_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygon_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonLoss),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygon_total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawScore),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripCount),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_weights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.envelope_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum, ``PEPSProofs.ReadoutBorn.sum_geometricMean_le_of_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum, ``Real.exp_sum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the D=7 polygon parameters and fourteen-law interpolation"
