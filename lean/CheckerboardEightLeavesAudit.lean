import PEPSProofs.CheckerboardEightLeaves
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.paired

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_pair, ``ENNReal.ofReal_pow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_mono, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_mono, ``pow_le_pow_right₀),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paired, ``PEPSProofs.ReadoutBorn.CheckerboardNine.core_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paired, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paired, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paired, ``ENNReal.ofReal_le_ofReal)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 common-density leaf and core moments"
