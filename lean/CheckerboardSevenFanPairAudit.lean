import PEPSProofs.CheckerboardSevenFanPair
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_partner
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_partner
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.outer_card
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bare_price
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bare_measurable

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_partner, ``PEPSProofs.ReadoutBorn.SevenBoundary.paired),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_partner, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.partner),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_partner, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_partner, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.partner),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_partner, ``QICLean.ComplexGaussian.coordinate_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_partner),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius_ae_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outer_card, ``PEPSProofs.ReadoutBorn.SevenBoundary.width),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outer_card, ``Fintype.card_prod),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_price, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_price, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.all_gaussianDimer_noGifts_endpoints),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_price, ``PEPSProofs.ReadoutBorn.SevenBoundary.outerOrder),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_partner),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.outerOrder)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for all nine bare dimer costs after keeping the marked bond"
