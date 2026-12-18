import PEPSProofs.CheckerboardSevenFanReceive
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_fed
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_fed, ``PEPSProofs.ReadoutBorn.SevenBoundary.fed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_fed, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_fed, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_absorb),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.fed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrivals),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.absorb_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``MeasureTheory.measurePreserving_prodAssoc),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost, ``MeasureTheory.lintegral_prod)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the exact integrated cost for a jointly purified recipient"
