import PEPSProofs.CheckerboardNinePairPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.block_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_broad
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.active_price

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.block_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.blockFee),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.block_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pairPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_broad, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_broad, ``PEPSProofs.ReadoutBorn.inverseFourth_weakly_decreasing),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_broad, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.block_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dim_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.large_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_broad),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.block_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pair_base)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 ordinary pair tariffs, including inactive endpoints"
