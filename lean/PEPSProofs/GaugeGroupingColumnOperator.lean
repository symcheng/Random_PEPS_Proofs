import PEPSProofs.GaugeGroupingColumnFactorization
import PEPSProofs.GaugeGroupingBoundaryIsometry
import QICLean.Analysis.KroneckerOperatorNorm

/-! Column perturbation and contractivity in the Euclidean operator norm. -/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

private abbrev ColumnIn (d k : ℕ) := (Fin (k+1) → Fin d) × Fin d × Fin d
private abbrev ColumnOut (p d k : ℕ) := (Fin (k+1) → Fin d) × (Fin (k+1) → Fin p)
private abbrev ColumnChoices (d k : ℕ) := Fin k → Fin d × Fin d
private abbrev ColumnFactors (k : ℕ) := Fin k ⊕ Fin (k+1)

private def gaugeColumnFactor {p d k : ℕ} (A : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (K : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (V : ColumnChoices d k) (f : ColumnFactors k) (o : ColumnOut p d k) (i : ColumnIn d k) : ℂ :=
  match f with
  | .inl j => K j (V j).1 (V j).2
  | .inr y => A y ![Fin.lastCases i.2.2 (fun j ↦ (V j).2) y, o.1 y,
      Fin.cases i.2.1 (fun j ↦ (V j).1) y, i.1 y] (o.2 y)

private theorem gaugeColumnMatrix_eq_finiteColumnMap {p d k : ℕ}
    (A : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ) (K : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    gaugeColumnMatrix A K = finiteColumnMap (gaugeColumnFactor A K) := by
  ext o i
  unfold gaugeColumnMatrix finiteColumnMap
  simp only [Matrix.of_apply, Fintype.prod_sum_type, gaugeColumnFactor]

/-- For fixed height and local dimensions, every exact native column has a common
entrywise-to-operator perturbation constant. -/
theorem gaugeColumnMatrix_perturbation {p d k : ℕ}
    (A B : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ) (K : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hA : ∀ y x s, ‖A y x s‖ ≤ 1) (hK : ∀ j x y, ‖K j x y‖ ≤ 1)
    (hAB : ∀ y x s, ‖B y x s - A y x s‖ ≤ u) :
    ‖gaugeColumnMatrix B K - gaugeColumnMatrix A K‖ ≤
      Fintype.card (ColumnOut p d k) * Fintype.card (ColumnIn d k) *
      (Fintype.card (ColumnChoices d k) * Fintype.card (ColumnFactors k) * 2 ^ Fintype.card (ColumnFactors k)) * u := by
  rw [gaugeColumnMatrix_eq_finiteColumnMap, gaugeColumnMatrix_eq_finiteColumnMap]
  apply finiteColumnMap_opNorm_sub_le _ _ u hu hu₁
  · rintro v (j | y) o i
    · exact hK _ _ _
    · exact hA _ _ _
  · rintro v (j | y) o i
    · simpa only [gaugeColumnFactor, sub_self, norm_zero] using hu
    · exact hAB _ _ _

private theorem l2_opNorm_diagonal_bool {I : Type*} [Fintype I] [DecidableEq I]
    (keep : I → Prop) [DecidablePred keep] :
    ‖Matrix.diagonal (fun i ↦ if keep i then (1 : ℂ) else 0)‖ ≤ 1 := by
  apply Matrix.l2_opNorm_le_of_forall (by norm_num)
  intro x
  rw [one_mul]
  change ‖WithLp.toLp 2 (Matrix.diagonal (fun i ↦ if keep i then (1 : ℂ) else 0) *ᵥ x)‖ ≤
    ‖WithLp.toLp 2 x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖(Matrix.diagonal (fun i ↦ if keep i then (1 : ℂ) else 0) *ᵥ x) i‖ ^ 2 ≤ ‖x i‖ ^ 2
  rw [Matrix.mulVec_diagonal]
  split <;> simp

/-- A column records an injective function of its incoming labels on its allowed
configurations. Such an exact reference column is contractive. -/
theorem l2_opNorm_maskedBasisInclusion {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (E : I ↪ O) (keep : I → Prop) [DecidablePred keep] :
    ‖Matrix.of (fun o i ↦ if keep i ∧ o = E i then (1 : ℂ) else 0)‖ ≤ 1 := by
  classical
  let D := Matrix.diagonal (fun i ↦ if keep i then (1 : ℂ) else 0)
  let J := Matrix.basisInclusion E
  have hJD : J * D = Matrix.of (fun o i ↦ if keep i ∧ o = E i then (1 : ℂ) else 0) := by
    ext o i
    rw [Matrix.mul_diagonal]
    by_cases ho : o = E i <;> by_cases hi : keep i <;>
      simp [J, Matrix.basisInclusion, Matrix.one_apply, ho, hi]
  have hJ : ‖J‖ ≤ 1 := by
    apply Matrix.l2_opNorm_le_of_forall (by norm_num)
    intro x
    rw [one_mul]
    change ‖WithLp.toLp 2 (J *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖
    have h := (Matrix.basisInclusion_isIsometry E)
    apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(EuclideanSpace.equiv O ℂ).symm (J *ᵥ x)‖ ^ 2 = ‖(EuclideanSpace.equiv I ℂ).symm x‖ ^ 2
    rw [← Matrix.re_star_dotProduct_self_eq_norm_sq, ← Matrix.re_star_dotProduct_self_eq_norm_sq,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [show Jᴴ * J = 1 from h, Matrix.one_mulVec]
  rw [← hJD]
  exact (Matrix.l2_opNorm_mul _ _).trans <| by
    simpa only [one_mul] using mul_le_mul hJ (l2_opNorm_diagonal_bool keep) (norm_nonneg D) zero_le_one

end PEPSProofs.GaugeGrouping
