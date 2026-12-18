import PEPSProofs.CheckerboardStarPlanarSummary
import PEPSProofs.CheckerboardStarTerminal

/-! Recompute an integer row from the planar cut and the price assigned
to each fresh input subset. Every subset appears with its exact divisor. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

inductive PlanarDeletionKind where
  | detached
  | signed
  | mixed
  deriving DecidableEq

/-- Split the pair case by collinearity. The empty subset has zero error. -/
def planarRestartUpper (black : Bool) (J : Finset StarPoint) : ℕ :=
  match J.card with
  | 1 => roundUp (starPrice black 0)
  | 2 =>
    if (J.image Prod.fst).card = 1 ∨ (J.image Prod.snd).card = 1 then roundUp (starPrice black 1)
    else roundUp (starPrice black 2)
  | 3 => roundUp (starPrice black 3)
  | _ => 0

namespace PlanarCutSummary

def spectators (s : PlanarCutSummary) (x : StarPoint) : Finset StarPoint := s.endpoints.erase x

def spectatorUpper (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint) : ℕ :=
  insertionSortedProductUpper grid ((s.spectators x).val.map fun y ↦
    roundUp (haar (black y) (s.profile y).1 (s.profile y).2))

theorem spectatorUpper_of_sorted (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint)
    (weights : List ℕ) (hSorted : weights.Pairwise (· ≤ ·))
    (hWeights : (weights : Multiset ℕ) = (s.spectators x).val.map (fun y ↦
      roundUp (haar (black y) (s.profile y).1 (s.profile y).2))) :
    s.spectatorUpper black x = weights.foldl mulUpper grid := by
  rw [spectatorUpper, insertionSortedProductUpper_eq]
  exact sortedProductUpper_of_sorted _ _ weights hWeights hSorted

def inputDivisor (s : PlanarCutSummary) (x : StarPoint) (J : Finset StarPoint) : ℕ :=
  6 ^ ((s.fresh x).card - J.card)

def priceInputs (s : PlanarCutSummary) (x : StarPoint) (price : Finset StarPoint → ℕ) : Multiset (ℕ × ℕ) :=
  ((s.fresh x).powerset).val.map fun J ↦ (s.inputDivisor x J, price J)

theorem priceInputs_eq (s : PlanarCutSummary) (x : StarPoint) (price : Finset StarPoint → ℕ) :
    s.priceInputs x price = pricedInputs (I := ↥((s.fresh x).powerset))
      (fun J ↦ s.inputDivisor x J.val) (fun J ↦ price J.val) := by
  unfold priceInputs pricedInputs
  rw [Finset.univ_eq_attach]
  let F := (s.fresh x).powerset
  let row : Finset StarPoint → ℕ × ℕ := fun J ↦ (s.inputDivisor x J, price J)
  change F.val.map row = F.attach.val.map (row ∘ Subtype.val)
  rw [← Multiset.map_map, Finset.attach_val, Multiset.attach_map_val]

/-- Admissible root choice for each form of the one-site estimate. -/
def ValidDeletion (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint)
    (kind : PlanarDeletionKind) : Prop :=
  x ∈ s.endpoints ∧ (black x = true ∨ ∀ y ∈ s.endpoints, black y = false) ∧
    match kind with
    | .detached => s.fresh x = ∅
    | .signed => (s.fresh x).Nonempty ∧ s.spectators x = ∅
    | .mixed => (s.fresh x).Nonempty

instance (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint)
    (kind : PlanarDeletionKind) : Decidable (s.ValidDeletion black x kind) := by
  unfold ValidDeletion
  cases kind <;> infer_instance

def deletionRow (s : PlanarCutSummary) (black : StarPoint → Bool) (x : StarPoint) (kind : PlanarDeletionKind)
    (matrix scalar : Finset StarPoint → ℕ) : TerminalRow :=
  let (o,c) := s.profile x
  let b := black x
  match kind with
  | .detached => .detached (roundUp (detached b o c)) (matrix ∅)
  | .signed => .signed (roundUp (signedPrice b o c)) (s.priceInputs x matrix)
  | .mixed =>
      .mixed (roundUp (matrixPrice b o c)) (roundUp (scalarPrice b o c)) (roundUp (crossPrice b o c))
        (s.spectatorUpper black x) (s.priceInputs x matrix) (s.priceInputs x scalar)

end PlanarCutSummary

end PEPSProofs.ReadoutBorn.CheckerboardStar
