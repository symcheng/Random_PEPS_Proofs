import PEPSProofs.CheckerboardStarPlanarMotion
import PEPSProofs.CheckerboardStarPlanarRow

/-! The local checks on one finite witness node. A child with a reference
must point to a smaller deletion depth and match the trimmed cut after
an exact color-preserving motion. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

structure PlanarWitnessHeader where
  cut : PlanarCutSummary
  upper : ℕ
  depth : ℕ
  scalarAllowance : ℕ

inductive PlanarWitnessBound where
  | generalStop (trim : Bool)
  | blackStarStop (trim : Bool)
  | starRestart
  | reference (index : ℕ) (motion : StarPlaneMotion)

structure PlanarWitnessInputs where
  subset : Finset StarPoint
  matrix : PlanarWitnessBound
  scalar : PlanarWitnessBound

structure PlanarWitnessNode where
  header : PlanarWitnessHeader
  root : StarPoint
  deletion : PlanarDeletionKind
  inputs : List PlanarWitnessInputs

namespace PlanarCutSummary

/-- Compute the integer general bound from the endpoint multiplicities. -/
def generalUpper (s : PlanarCutSummary) (black : StarPoint → Bool) : ℕ :=
  if s.endpoints = ∅ then 0 else
    let b := (s.endpoints.filter fun x ↦ black x = true).card
    insertionSortedProductUpper (roundUp (mixedFactor b)) (s.endpoints.val.map fun x ↦
      roundUp (weight (black x) (s.profile x).1 (s.profile x).2))

/-- The finite table may supply the sorted weight list separately from
the ranks and the integer fold, so checking never needs to rerun a sort. -/
theorem generalUpper_of_sorted (s : PlanarCutSummary) (black : StarPoint → Bool) (hFrontier : s.endpoints ≠ ∅)
    (weights : List ℕ) (hSorted : weights.Pairwise (· ≤ ·))
    (hWeights : (weights : Multiset ℕ) = (s.endpoints.val.map fun x ↦
      roundUp (weight (black x) (s.profile x).1 (s.profile x).2))) :
    s.generalUpper black = weights.foldl mulUpper
      (roundUp (mixedFactor (s.endpoints.filter fun x ↦ black x = true).card)) := by
  simp only [generalUpper, ite_eq_right hFrontier, insertionSortedProductUpper_eq]
  exact sortedProductUpper_of_sorted _ _ weights hWeights hSorted

end PlanarCutSummary

namespace PlanarWitnessNode

def child (node : PlanarWitnessNode) (J : Finset StarPoint) (keep : Bool) : PlanarCutSummary :=
  node.header.cut.eraseRoot node.root J keep

/-- A reference uses a shorter horizon. Scalar branches consume one
continuation allowance while matrix branches reset it. -/
def ValidReference (node : PlanarWitnessNode) (J : Finset StarPoint) (keep : Bool)
    (motion : StarPlaneMotion) (other : PlanarWitnessHeader) : Prop :=
  motion.PreservesColor ∧ other.cut = ((node.child J keep).trim.map motion) ∧
    other.depth < node.header.depth ∧ (keep = true ∨ 0 < node.header.scalarAllowance) ∧
    other.scalarAllowance = (if keep then 2 else node.header.scalarAllowance - 1)

instance (node : PlanarWitnessNode) (J : Finset StarPoint) (keep : Bool)
    (motion : StarPlaneMotion) (other : PlanarWitnessHeader) : Decidable (node.ValidReference J keep motion other) := by
  unfold ValidReference
  infer_instance

def checkChild (node : PlanarWitnessNode) (black : StarPoint → Bool) (lookup : ℕ → Option PlanarWitnessHeader)
    (J : Finset StarPoint) (keep : Bool) : PlanarWitnessBound → Option ℕ
  | .generalStop trim =>
      let child := node.child J keep
      let s := if trim then child.trim else child
      if (s.endpoints.filter fun y ↦ black y = true).card ≤ 3 then some (s.generalUpper black) else none
  | .blackStarStop trim =>
      let child := node.child J keep
      let s := if trim then child.trim else child
      if s.endpoints.card ≤ 3 ∧ s.selectedLegs.card = s.endpoints.card ∧
          (∀ y ∈ s.endpoints, black y = true) then
        some (planarRestartUpper true s.endpoints)
      else none
  | .starRestart =>
      if J.card ≤ 3 ∧ (keep = false ∨ node.header.cut.spectators node.root = ∅) then
        some (planarRestartUpper (!(black node.root)) J)
      else none
  | .reference index motion => do
      let other ← lookup index
      if node.ValidReference J keep motion other then some other.upper else none

theorem checkChild_reference_iff (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep : Bool)
    (index : ℕ) (motion : StarPlaneMotion) (upper : ℕ) :
    node.checkChild black lookup J keep (.reference index motion) = some upper ↔
      ∃ other, lookup index = some other ∧ node.ValidReference J keep motion other ∧ other.upper = upper := by
  cases h : lookup index with
  | none => simp [checkChild, h]
  | some other =>
      by_cases hv : node.ValidReference J keep motion other <;> simp [checkChild, h, hv]

def checkInputs (node : PlanarWitnessNode) (black : StarPoint → Bool) (lookup : ℕ → Option PlanarWitnessHeader) :
    Option (List (Finset StarPoint × ℕ × ℕ)) :=
  node.inputs.mapM (fun row ↦ do
      let m ← node.checkChild black lookup row.subset true row.matrix
      let u ← if node.deletion = PlanarDeletionKind.mixed then
        node.checkChild black lookup row.subset false row.scalar else some 0
      pure (row.subset, m, u))

def chargeFromInputs (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (ledger : List (Finset StarPoint × ℕ × ℕ)) : ℕ :=
  let price (J : Finset StarPoint) := ((ledger.find? fun row ↦ row.1 == J).map Prod.snd).getD (0, 0)
  let row := node.header.cut.deletionRow black node.root node.deletion (fun J ↦ (price J).1) (fun J ↦ (price J).2)
  row.chargeAt 99999 100000

/-- Recompute the row from the complete list of input subsets. Every
entry is checked before the arithmetic row is evaluated. -/
def check (node : PlanarWitnessNode) (black : StarPoint → Bool) (lookup : ℕ → Option PlanarWitnessHeader) : Bool :=
  let h := node.header
  if 0 < h.depth ∧ h.cut.ValidDeletion black node.root node.deletion ∧
      (node.inputs.map PlanarWitnessInputs.subset).toFinset = (h.cut.fresh node.root).powerset then
    match node.checkInputs black lookup with
    | none => false
    | some ledger => decide (node.chargeFromInputs black ledger ≤ h.upper)
  else false

/-- A certificate may supply ledger and charge checks as separate proofs.
This lets the kernel reuse each checked child price in the final row. -/
theorem check_of_input_data (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) {ledger : List (Finset StarPoint × ℕ × ℕ)}
    (hReady : 0 < node.header.depth ∧ node.header.cut.ValidDeletion black node.root node.deletion ∧
      (node.inputs.map PlanarWitnessInputs.subset).toFinset = (node.header.cut.fresh node.root).powerset)
    (hInputs : node.checkInputs black lookup = some ledger)
    (hCharge : node.chargeFromInputs black ledger ≤ node.header.upper) : node.check black lookup = true := by
  simp [check, hReady, hInputs, hCharge]

end PlanarWitnessNode

end PEPSProofs.ReadoutBorn.CheckerboardStar
