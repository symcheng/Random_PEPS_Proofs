import PEPSProofs.CheckerboardNinePeeling
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_lower
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.normalized
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.site_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.edge_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.edge_comm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.price_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.total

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardNine.spin_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.edge_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.edge_comm, ``PEPSProofs.ReadoutBorn.wickSpinDistance_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.root, ``PEPSProofs.ReadoutBorn.CheckerboardNine.boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.root, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.price_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_by_site),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.edge_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.edge_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.normalized),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.site_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.root),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.total, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_bounds)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 measured-root peeling with physical ranks one and two"
