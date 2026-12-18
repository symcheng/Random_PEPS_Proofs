import QICLean.Algebra.MatrixUnitaryBetween
import QICLean.Algebra.MatrixAux
import PEPSProofs.GaugeGroupingDigits

/-! An isometric boundary record tensored with the central wire output. -/

open scoped BigOperators Matrix InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {I O P : Type*} [Fintype I] [Fintype O] [Fintype P] [DecidableEq I]

/-- Disjoint groups of physical digits record all boundary virtual labels. -/
def boundaryDigitsEmbedding (E : Type*) {p d : ℕ} (hp : 2 ≤ p) :
    (E → Fin d) ↪ (E × Fin (Nat.clog p d) → Fin p) where
  toFun x ej := encodedDigits hp (x ej.1) ej.2
  inj' := by
    intro a b hab
    funext e
    exact encodedDigits_injective hp (funext fun j ↦ congrFun hab (e, j))

/-- The combined digit encoder, with one physical register for each boundary leg. -/
def boundaryDigitsMatrix (E : Type*) [Fintype E] [DecidableEq E] {p d : ℕ} (hp : 2 ≤ p) :
    Matrix (E × Fin (Nat.clog p d) → Fin p) (E → Fin d) ℂ :=
  Matrix.basisInclusion (boundaryDigitsEmbedding E hp)

theorem boundaryDigitsMatrix_isIsometry (E : Type*) [Fintype E] [DecidableEq E]
    {p d : ℕ} (hp : 2 ≤ p) :
    (boundaryDigitsMatrix E (d := d) hp).IsIsometry :=
  Matrix.basisInclusion_isIsometry _

/-- The boundary label is stored by `E` and the central circuit emits `ξ`. -/
def boundaryRecordMap (E : Matrix O I ℂ) (ξ : EuclideanSpace ℂ P) : Matrix (O × P) I ℂ :=
  Matrix.of fun op i ↦ E op.1 i * ξ op.2

private theorem norm_mulVec_of_isometry (E : Matrix O I ℂ) (hE : E.IsIsometry) (x : I → ℂ) :
    ‖WithLp.toLp 2 (E *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(EuclideanSpace.equiv O ℂ).symm (E *ᵥ x)‖ ^ 2 =
    ‖(EuclideanSpace.equiv I ℂ).symm x‖ ^ 2
  rw [← Matrix.re_star_dotProduct_self_eq_norm_sq, ← Matrix.re_star_dotProduct_self_eq_norm_sq,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [show Eᴴ * E = 1 from hE, Matrix.one_mulVec]

omit [Fintype O] [Fintype P] [DecidableEq I] in
private theorem boundaryRecordMap_mulVec_apply (E : Matrix O I ℂ) (ξ : EuclideanSpace ℂ P)
    (x : I → ℂ) (o : O) (p : P) :
    (boundaryRecordMap E ξ *ᵥ x) (o,p) = (E *ᵥ x) o * ξ p := by
  simp only [Matrix.mulVec, dotProduct, boundaryRecordMap, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every boundary vector is scaled by exactly the norm of the emitted state.
In particular, a lower bound on that norm is a lower bound on every singular value. -/
theorem norm_boundaryRecordMap_mulVec (E : Matrix O I ℂ) (hE : E.IsIsometry)
    (ξ : EuclideanSpace ℂ P) (x : I → ℂ) :
    ‖WithLp.toLp 2 (boundaryRecordMap E ξ *ᵥ x)‖ = ‖ξ‖ * ‖WithLp.toLp 2 x‖ := by
  rw [← norm_mulVec_of_isometry E hE x]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 (fun _ : P ↦ ℂ),
    PiLp.norm_sq_eq_of_L2 (fun _ : O ↦ ℂ),
    PiLp.norm_sq_eq_of_L2 (fun _ : O × P ↦ ℂ), Fintype.sum_prod_type]
  simp only [boundaryRecordMap_mulVec_apply, norm_mul, mul_pow]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_comm _ _

end PEPSProofs.GaugeGrouping
