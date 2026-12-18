import PEPSProofs.CheckerboardNineDimerTable
import PEPSProofs.CheckerboardNineDimerLarge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.large_rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.dim_lower
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.broad_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.broad_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.broad_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.large_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.reduce_to_nine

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_cast, ``PEPSProofs.ReadoutBorn.inverseFourth_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_le, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_swap),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_nonneg, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.large_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dim_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.large_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.large_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.large_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.large_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.broad_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.reduce_to_nine, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dim_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.reduce_to_nine, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_mono)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for 24 pairs of original Gaussian dimer moments at D = 9"
