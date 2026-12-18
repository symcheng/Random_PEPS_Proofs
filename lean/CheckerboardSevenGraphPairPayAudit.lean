import PEPSProofs.CheckerboardSevenGraphPairPay
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_mixed
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_trace
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_bound
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_joint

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairBill),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact, ``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact, ``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_exact),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_trace_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_mixed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairRate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_mixed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_joint, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_joint, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for joint actual costs using the stated native endpoint hypotheses"
