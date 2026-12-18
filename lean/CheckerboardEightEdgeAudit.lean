import PEPSProofs.CheckerboardEightEdge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.site_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.edge_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.edge_comm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.normalized
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.predecessor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.root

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_nonneg, ``PEPSProofs.ReadoutBorn.wickSpinEdgeWeight_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_comm, ``PEPSProofs.ReadoutBorn.wickSpinDistance_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardEight.spin_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardEight.normalized),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardEight.site_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root, ``PEPSProofs.ReadoutBorn.CheckerboardEight.root_base),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root, ``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 root, edge and distinct predecessor bounds"
