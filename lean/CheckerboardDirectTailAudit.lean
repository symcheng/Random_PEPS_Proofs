import PEPSProofs.CheckerboardDirectTail
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.exterior_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.sum_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.summed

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.exterior_sum, ``PEPSProofs.ReadoutBorn.readoutExterior_sum_le_rooted_torus_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.exterior_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sum_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.rootCost_ne_top),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.caps_mix),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.summed, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for exterior sum with explicit polygon inputs"
