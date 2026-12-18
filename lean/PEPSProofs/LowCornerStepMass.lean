import PEPSProofs.CheckerboardGraphSignedTilt
import PEPSProofs.FrontierContactScalarMass
import QICLean.Algebra.FrobeniusHilbert

/-! Both physical input masses are sums over the same fresh vertices.
Reversing the two profiles changes the sign of a coordinate and leaves
the squared mass unchanged. -/

namespace PEPSProofs.LowCorner

open Matrix ReadoutBorn
open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction)
open scoped Matrix Matrix.Norms.Frobenius

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

private theorem square_independent {ι : Type*} (a b : Fintype ι) (M : Matrix ι ι ℂ) :
    @frobeniusNormSq ι ι a a M = @frobeniusNormSq ι ι b b M := by
  rw [Subsingleton.elim a b]

theorem observedErrorAt_comm (c : Cut G) (A : SiteRows G D p) (U U' : Finset V) :
    c.observedErrorAt A U U' = c.observedErrorAt A U' U := by
  unfold Cut.observedErrorAt
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub (c.selectedState A U), Matrix.neg_mul, Matrix.trace_neg, norm_neg]

open Classical in
/-- The matrix branch retains every old spectator. -/
theorem matrix_mass_eq_children [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) :
    let E := checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U) -
      checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U')
    (∑ j : c.OtherSelectedEdge x → Direction D,
      frobeniusNormSq (readRight E (indexedObservable j))) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        (c.child x J true).observedErrorAt A U U' := by
  dsimp only
  rw [checkerboardChildMarginal_cutState, checkerboardChildMarginal_cutState]
  refine (c.sum_contact_spectator_mass_eq_children x hx A U' U).trans ?_
  exact Finset.sum_congr rfl fun J _ ↦ congrArg (_ * ·) (observedErrorAt_comm _ A U' U)

/-- The scalar branch traces all old spectators, including those with
an endpoint at one of the fresh vertices. -/
theorem scalar_mass_eq_children [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) :
    let E := checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U) -
      checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U')
    frobeniusNormSq (partialTraceRight E) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        (c.child x J false).observedErrorAt A U U' := by
  dsimp only
  rw [checkerboardChildMarginal_cutState, checkerboardChildMarginal_cutState]
  have h := c.contactScalarMass_eq_scalar_children x hx A U' U
  -- `contactScalarMass` uses the classical decision procedure for fresh edges.
  let : DecidableEq (c.FreshEdge x) := Classical.decEq _
  refine (square_independent _ (inferInstanceAs (Fintype (c.FreshEdge x → Fin D))) _).trans ?_
  refine h.trans ?_
  exact Finset.sum_congr rfl fun J _ ↦ congrArg (_ * ·) (observedErrorAt_comm _ A U' U)

/-- The coefficient multiplying the Gaussian probe uses the transpose of
the partial trace in the numbering convention of the root channel. -/
theorem partialTrace_eq_coefficient_transpose (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    partialTraceRight (checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U)) =
      (checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState A U))ᵀ := by
  rw [checkerboardRootInputCoefficient, Matrix.transpose_transpose]

end PEPSProofs.LowCorner
