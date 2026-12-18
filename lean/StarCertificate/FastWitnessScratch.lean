import FastTariffScratch
import PEPSProofs.CheckerboardStarPlanarWitnessTable

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

namespace PlanarCutSummary

def generalUpperCached (s : PlanarCutSummary) (black : StarPoint → Bool) : ℕ :=
  if s.endpoints = ∅ then 0 else
    let b := (s.endpoints.filter fun x ↦ black x = true).card
    insertionSortedProductUpper (roundUp (mixedFactor b)) (s.endpoints.val.map fun x ↦
      (cachedIntegerTariff (black x) (s.profile x).1 (s.profile x).2).weight)

theorem generalUpperCached_eq (s : PlanarCutSummary) (black : StarPoint → Bool) :
    s.generalUpperCached black = s.generalUpper black := by
  simp only [generalUpperCached, generalUpper, cachedIntegerTariff_eq, integerTariff]

def spectatorUpperCached (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint) : ℕ :=
  insertionSortedProductUpper grid ((s.spectators x).val.map fun y ↦
    (cachedIntegerTariff (black y) (s.profile y).1 (s.profile y).2).haar)

theorem spectatorUpperCached_eq (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint) :
    s.spectatorUpperCached black x = s.spectatorUpper black x := by
  simp only [spectatorUpperCached, spectatorUpper, cachedIntegerTariff_eq, integerTariff]

def deletionRowCached (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint)
    (kind : PlanarDeletionKind) (matrix scalar : Finset StarPoint → ℕ) : TerminalRow :=
  let row := cachedIntegerTariff (black x) (s.profile x).1 (s.profile x).2
  match kind with
  | .detached => .detached row.detached (matrix ∅)
  | .signed => .signed row.signed (s.priceInputs x matrix)
  | .mixed => .mixed row.matrix row.scalar row.cross (s.spectatorUpperCached black x)
      (s.priceInputs x matrix) (s.priceInputs x scalar)

theorem deletionRowCached_eq (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint)
    (kind : PlanarDeletionKind) (matrix scalar : Finset StarPoint → ℕ) :
    s.deletionRowCached black x kind matrix scalar = s.deletionRow black x kind matrix scalar := by
  cases kind <;>
    simp [deletionRowCached, deletionRow, cachedIntegerTariff_eq, integerTariff, spectatorUpperCached_eq]

end PlanarCutSummary

namespace PlanarWitnessNode

def checkChildCached (node : PlanarWitnessNode) (black : StarPoint → Bool) (lookup : ℕ → Option PlanarWitnessHeader)
    (J : Finset StarPoint) (keep : Bool) (witness : PlanarWitnessBound) : Option ℕ :=
  match witness with
  | .generalStop trim =>
      let child := node.child J keep
      let s := if trim then child.trim else child
      if (s.endpoints.filter fun y ↦ black y = true).card ≤ 3 then some (s.generalUpperCached black) else none
  | other => node.checkChild black lookup J keep other

theorem checkChildCached_eq (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep : Bool)
    (witness : PlanarWitnessBound) :
    node.checkChildCached black lookup J keep witness = node.checkChild black lookup J keep witness := by
  cases witness <;> simp [checkChildCached, checkChild, PlanarCutSummary.generalUpperCached_eq]

def checkInputsCached (node : PlanarWitnessNode) (black : StarPoint → Bool) (lookup : ℕ → Option PlanarWitnessHeader) :
    Option (List (Finset StarPoint × ℕ × ℕ)) :=
  node.inputs.mapM (fun row ↦ do
      let m ← node.checkChildCached black lookup row.subset true row.matrix
      let u ← if node.deletion = PlanarDeletionKind.mixed then
        node.checkChildCached black lookup row.subset false row.scalar else some 0
      pure (row.subset, m, u))

theorem checkInputsCached_eq (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) :
    node.checkInputsCached black lookup = node.checkInputs black lookup := by
  simp only [checkInputsCached, checkInputs, checkChildCached_eq]

def checkCached (node : PlanarWitnessNode) (black : StarPoint → Bool) (lookup : ℕ → Option PlanarWitnessHeader) : Bool :=
  let h := node.header
  if 0 < h.depth ∧ h.cut.ValidDeletion black node.root node.deletion ∧
      (node.inputs.map PlanarWitnessInputs.subset).toFinset = (h.cut.fresh node.root).powerset then
    match node.checkInputsCached black lookup with
    | none => false
    | some ledger =>
      let price (J : Finset StarPoint) := ((ledger.find? fun row ↦ row.1 == J).map Prod.snd).getD (0, 0)
      let row := node.header.cut.deletionRowCached black node.root node.deletion
        (fun J ↦ (price J).1) (fun J ↦ (price J).2)
      decide (row.chargeAt 99999 100000 ≤ h.upper)
  else false

theorem checkCached_eq (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) :
    node.checkCached black lookup = node.check black lookup := by
  simp only [checkCached, check, checkInputsCached_eq,
    PlanarCutSummary.deletionRowCached_eq, chargeFromInputs]
  split_ifs <;> try rfl

end PlanarWitnessNode

namespace PlanarWitnessTable

def checkBlockCached (table : PlanarWitnessTable) (black : StarPoint → Bool) (block : ℕ) : Bool :=
  match table.blocks[block]? with
  | none => false
  | some nodes => nodes.all fun n ↦ n.checkCached black table.lookup

theorem checkBlockCached_eq (table : PlanarWitnessTable) (black : StarPoint → Bool) (block : ℕ) :
    table.checkBlockCached black block = table.checkBlock black block := by
  simp only [checkBlockCached, checkBlock, PlanarWitnessNode.checkCached_eq]
  cases table.blocks[block]? <;> rfl

end PlanarWitnessTable

#print axioms PlanarWitnessTable.checkBlockCached_eq

end PEPSProofs.ReadoutBorn.CheckerboardStar
