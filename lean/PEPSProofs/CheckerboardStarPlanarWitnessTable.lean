import PEPSProofs.CheckerboardStarPlanarWitness

/-! Each block checks its rows against the same table of witness nodes.
In particular, a referenced price must be the price in an actual checked
row in the table. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

structure PlanarWitnessTable where
  blockSize : ℕ
  blocks : Array (Array PlanarWitnessNode)

namespace PlanarWitnessTable

/-- External witness indices start at one. -/
def node? (table : PlanarWitnessTable) (index : ℕ) : Option PlanarWitnessNode := do
  if index = 0 then none else
    let offset := index - 1
    let block ← table.blocks[offset / table.blockSize]?
    block[offset % table.blockSize]?

def lookup (table : PlanarWitnessTable) (index : ℕ) : Option PlanarWitnessHeader :=
  (table.node? index).map PlanarWitnessNode.header

def checkBlock (table : PlanarWitnessTable) (black : StarPoint → Bool) (block : ℕ) : Bool :=
  match table.blocks[block]? with
  | none => false
  | some nodes => nodes.all fun n ↦ n.check black table.lookup

/-- The lookup and the block checks address the same data. -/
theorem checked_of_node (table : PlanarWitnessTable) (black : StarPoint → Bool)
    (hBlocks : ∀ block < table.blocks.size, table.checkBlock black block = true)
    {index : ℕ} {node : PlanarWitnessNode} (hNode : table.node? index = some node) :
    node.check black table.lookup = true := by
  have hIndex : index ≠ 0 := by
    intro h
    subst index
    simp [node?] at hNode
  let offset := index - 1
  have hNode' : (table.blocks[offset / table.blockSize]?.bind
      fun rows ↦ rows[offset % table.blockSize]?) = some node := by
    simpa [node?, hIndex, offset] using hNode
  obtain ⟨rows, hRows, hMember⟩ := Option.bind_eq_some_iff.mp hNode'
  obtain ⟨hBlock, _⟩ := Array.getElem?_eq_some_iff.mp hRows
  have hAll := hBlocks _ hBlock
  change (match table.blocks[offset / table.blockSize]? with
    | none => false
    | some rows => rows.all fun n ↦ n.check black table.lookup) = true at hAll
  rw [hRows] at hAll
  exact Array.all_eq_true_iff_forall_mem.mp hAll node (Array.mem_of_getElem? hMember)

/-- A checked reference identifies the actual row supplying the child
price, with a strictly shorter depth in the same certificate. -/
theorem checked_of_reference (table : PlanarWitnessTable) (black : StarPoint → Bool)
    (hBlocks : ∀ block < table.blocks.size, table.checkBlock black block = true)
    (node : PlanarWitnessNode) (J : Finset StarPoint) (keep : Bool) (motion : StarPlaneMotion)
    {index upper : ℕ} (hRef : node.checkChild black table.lookup J keep (.reference index motion) = some upper) :
    ∃ other, table.node? index = some other ∧ node.ValidReference J keep motion other.header ∧
      other.header.upper = upper ∧ other.check black table.lookup = true := by
  obtain ⟨header, hLookup, hValid, hPrice⟩ :=
    (PlanarWitnessNode.checkChild_reference_iff node black table.lookup J keep index motion upper).mp hRef
  unfold lookup at hLookup
  cases hNode : table.node? index with
  | none => simp [hNode] at hLookup
  | some other =>
    have he : other.header = header := by simpa [hNode] using hLookup
    subst header
    exact ⟨other, rfl, hValid, hPrice, table.checked_of_node black hBlocks hNode⟩

/-- A normalized reference can continue in the parent's coordinates.
The new frame cancels the child's normalization while preserving color. -/
theorem checked_reference_in_frame (table : PlanarWitnessTable) (black : StarPoint → Bool)
    (hBlocks : ∀ block < table.blocks.size, table.checkBlock black block = true)
    (node : PlanarWitnessNode) (J : Finset StarPoint) (keep : Bool) (motion frame : StarPlaneMotion)
    (hFrame : frame.PreservesColor) {index upper : ℕ}
    (hRef : node.checkChild black table.lookup J keep (.reference index motion) = some upper) :
    ∃ other, table.node? index = some other ∧ other.check black table.lookup = true ∧
      other.header.depth < node.header.depth ∧ other.header.upper = upper ∧
      (frame.comp motion.inverse).PreservesColor ∧
      other.header.cut.map (frame.comp motion.inverse) = (node.child J keep).trim.map frame := by
  obtain ⟨other, hOther, hValid, hPrice, hCheck⟩ :=
    table.checked_of_reference black hBlocks node J keep motion hRef
  refine ⟨other, hOther, hCheck, hValid.2.2.1, hPrice,
    frame.comp_preservesColor _ hFrame (motion.inverse_preservesColor hValid.1), ?_⟩
  rw [← PlanarCutSummary.map_comp, hValid.2.1, PlanarCutSummary.map_inverse]

end PlanarWitnessTable

end PEPSProofs.ReadoutBorn.CheckerboardStar
