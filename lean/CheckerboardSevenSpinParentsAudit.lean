import Lean
import PEPSProofs.CheckerboardSevenSpinGenerated.Checked

/-! Check that all batches occur in the audited spin proof, including the
chosen orientation of every pair, both endpoints, and the bridge lemmas. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven
open Lean Elab Command

#print axioms certifiedSpinChecks

set_option maxHeartbeats 0 in
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← Lean.collectAxioms ``certifiedSpinChecks).filter (fun k ↦ !standard.contains k)
  unless extra.isEmpty do throwError m!"Unexpected axioms {extra}"
  let edges : List (Name × List Name) := [
    (``certifiedSpinChecks, [``spinChecks_of_parents, ``wickEightSixCachedOrbit_eq, ``spinParents]),
    (``pairCheck_of_blocks, [``blockTotals_eq]),
    (``blockTotals_eq, [``blockMoments_eq]),
    (``blockMoments_eq, [``blockKernel_eq]),
    (``blockKernel_eq, [``fastSectorTotal_eq, ``slotNumerator_eq]),
    (``slotNumerator_eq, [``fastCayley_eq, ``fastFreeAt_eq]),
    (``checkedEnds_sound, [``packedEndCheck_sound])]
  for (name, required) in edges do
    let uses := (← getConstInfo name).getUsedConstantsAsSet
    for dep in required do
      unless uses.contains dep do throwError m!"{name} does not use {dep}"
  let parents := (← getConstInfo ``spinParents).getUsedConstantsAsSet
  let pad := fun (i : Nat) ↦ if i < 10 then s!"00{i}" else if i < 100 then s!"0{i}" else toString i
  let root := `PEPSProofs.ReadoutBorn.CheckerboardSeven
  let block := Name.str root "SpinBlocks"
  unless wickEightSixData.size == 148 do throwError "Incorrect orbit count"
  let mut pairs := 0
  let mut terms := 0
  let mut blockCount := 0
  for a in [:148] do
    let parent := Name.str root s!"spinParent{pad a}"
    unless parents.contains parent do throwError m!"Missing {parent}"
    let decl ← getConstInfo parent
    unless decl matches .thmInfo _ do throwError m!"Not a theorem: {parent}"
    let uses := decl.getUsedConstantsAsSet
    for dep in [``pairCheck_of_blocks, Name.str block s!"leftOk{pad a}"] do
      unless uses.contains dep do throwError m!"{parent} does not use {dep}"
    let m := wickEightSixData[a]!.2.2
    for b in [:148] do
      let n := wickEightSixData[b]!.2.2
      let right := Name.str block s!"rightOk{pad b}"
      let proof := Name.str block s!"blocks{pad a}_{pad b}"
      if n < m ∨ (n = m ∧ a ≤ b) then
        for dep in [right, proof] do
          unless uses.contains dep do throwError m!"{parent} does not use {dep}"
        pairs := pairs + 1
        terms := terms + n
        blockCount := blockCount + (n + 7) / 8
      else
        if uses.contains proof then throwError m!"Wrong orientation: {proof}"
  unless pairs == 11026 && terms == 1975004 && blockCount == 247296 do
    throwError m!"Unexpected totals {pairs}, {terms}, {blockCount}"
  logInfo m!"Checked 148 spin parents, {pairs} direct pairs, {terms} terms, {blockCount} blocks"

end PEPSProofs.ReadoutBorn.CheckerboardSeven
