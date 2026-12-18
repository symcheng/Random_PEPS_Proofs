import PEPSProofs.CheckerboardSevenFanNative
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_linkMatrix
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_twoLinks
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.one_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.two_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_linkMatrix, ``PEPSProofs.ReadoutBorn.SevenBoundary.linkMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_linkMatrix, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_twoLinks, ``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_twoLinks, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_linkMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.dimerMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.fed_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_twins),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.dimerMoment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one and two received links with their original native laws"
