import PEPSProofs.CheckerboardDirectDecay
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.spin
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.positive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.packing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.caps_mix
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.gain_sq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.area_lt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_lt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.endpoint
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.rate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.support_decay
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform

#print axioms PEPSProofs.ReadoutBorn.checkerboard_leafCount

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.positive, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.costs),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.packing, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.costs),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.packing, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.spin),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.packing, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.area_lt, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.spin),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.area_lt, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.area_lt, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.gain_sq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_lt, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.spin),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_lt, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_lt, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.gain_sq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_mono, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.endpoint, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.gain_sq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.rate, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.area_lt),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.rate, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_lt),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.rate, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.perimeter_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.rate, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.endpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.rate, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.spin),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support_decay, ``PEPSProofs.ReadoutBorn.checkerboard_leafCount),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support_decay, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.support),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.support_decay, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.packing),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.support_decay),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.rate)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for uniform fractional decay of a binary exterior component"
