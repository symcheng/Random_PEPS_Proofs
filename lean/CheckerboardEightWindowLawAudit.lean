import PEPSProofs.CheckerboardEightWindowLaw
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.site_bias
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSite
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localPolygon
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_bias, ``PEPSProofs.ReadoutBorn.CheckerboardEight.qSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_bias, ``PEPSProofs.ReadoutBorn.CheckerboardEight.color),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_bias, ``PEPSProofs.ReadoutBorn.CheckerboardEight.bias),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSite, ``Real.log_prod),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSite, ``Real.log_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSite, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSite, ``PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localPolygon, ``PEPSProofs.ReadoutBorn.CheckerboardEight.turns),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localPolygon, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localPolygon, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localPolygon, ``PEPSProofs.ReadoutBorn.CheckerboardEight.polygonLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardEight.site_bias),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localPolygon),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardEight.bias_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lawLog)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: sum both site and polygon logarithms on the torus."
