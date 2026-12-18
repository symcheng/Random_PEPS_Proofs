import PEPSProofs.CheckerboardStarTorusWitnessEntry

/-! Bind the root of a checked table to the price of its canonical star. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem witnessOfCheckedRoot (center : Bool) (shape : Fin 4) {table : PlanarWitnessTable}
    {index depth upper : ℕ} {cut : PlanarCutSummary}
    (blocks : ∀ i < table.blocks.size, table.checkBlock (starPlanarBlack center) i = true)
    (root : ∃ node, table.node? index = some node ∧
      node.check (starPlanarBlack center) table.lookup = true ∧
      node.header.depth = depth ∧ node.header.upper = upper ∧ node.header.cut = cut)
    (canonical : cut = PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape))
    (horizon : depth ≤ 10)
    (strict : upper < roundDown (starPrice (!center) shape)) :
    Nonempty (IsolatedStarWitness center shape) := by
  obtain ⟨node, hi, _, hd, hu, hc⟩ := root
  refine ⟨⟨table, blocks, index, node, hi, ⟨false, false, false, (0, 0)⟩, rfl,
    ?_, hd.trans_le horizon, hu.trans_lt strict⟩⟩
  rw [hc, canonical]
  fin_cases shape <;> decide +kernel

-- Check every edge from the witness to its table and root, then through
-- the generated groups down to each block, including a short last group.
open Lean Elab Command in
def auditStarWitness (witness : Name) (stem : String) (count : ℕ) : CommandElabM Unit := do
  let ns := `PEPSProofs.ReadoutBorn.CheckerboardStar
  let tableName := Name.str ns s!"{stem}WitnessTable_checked"
  let rootName := Name.str ns s!"{stem}WitnessTable_root"
  let proof ← getConstInfo witness
  for dep in [tableName, rootName] do
    unless proof.getUsedConstantsAsSet.contains dep do
      throwError m!"{witness} does not use {dep}"
  let table ← getConstInfo tableName
  let groups := table.getUsedConstantsAsSet
  for i in [:(count + 7) / 8] do
    let name := Name.str ns s!"{stem}WitnessGroup{i}_checked"
    unless groups.contains name do
      throwError m!"{tableName} does not use {name}"
    let group ← getConstInfo name
    let blocks := group.getUsedConstantsAsSet
    for k in [8 * i:min (8 * (i + 1)) count] do
      let block := Name.str ns s!"{stem}WitnessBlock{k}_checked"
      unless blocks.contains block do
        throwError m!"{name} does not use {block}"
  let axioms ← Lean.collectAxioms witness
  let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
  unless extra.isEmpty do
    throwError m!"{witness} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn.CheckerboardStar
