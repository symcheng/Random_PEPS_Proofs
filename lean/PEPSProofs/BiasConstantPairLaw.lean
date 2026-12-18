import PEPSProofs.ReadoutSeedCovariance

/-! The Gaussian law in `bias:eq:pairedprojection`. Each physical row is
contracted with the same deterministic coefficients after conditioning. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped Matrix ComplexConjugate

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Transfer the row Gram comparison to the circular coordinates of variance one. -/
private theorem pairMatrix_law {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix (Fin 2) J ℂ) :
    (law J).map (fun x ↦ M *ᵥ fun i ↦ coordinate i x) =
      ((stdGaussian (EuclideanSpace ℂ J)).map M.toEuclideanLin).map
        (fun y ↦ (Real.sqrt 2 : ℂ)⁻¹ • y.ofLp) := by
  have hM := M.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have h : Measurable (fun y : EuclideanSpace ℂ (Fin 2) ↦ (Real.sqrt 2 : ℂ)⁻¹ • y.ofLp) :=
    by fun_prop
  rw [Measure.map_map h hM, ← law_map_sampleEquiv,
    Measure.map_map (h.comp hM) sampleEquiv.continuous.measurable]
  congr 1
  funext x
  rw [coordinate_eq, Matrix.mulVec_smul]
  rfl

variable {α : Type*} [Fintype α]

private def pairRows (c : α → ℂ) : Matrix (Fin 2) (Fin 2 × α) ℂ :=
  Matrix.of fun s j ↦ if s = j.1 then c j.2 else 0

private theorem pairRows_mulVec (c : α → ℂ) (v : Fin 2 × α → ℂ) (s : Fin 2) :
    (pairRows c *ᵥ v) s = ∑ i, c i * v (s, i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, pairRows, ite_mul]

private theorem pairRows_gram (c : α → ℂ) (ρ : ℝ)
    (hρ : ρ ^ 2 = ∑ i, ‖c i‖ ^ 2) :
    pairRows c * (pairRows c)ᴴ =
      diagonal (fun _ : Fin 2 ↦ (ρ : ℂ)) * (diagonal fun _ : Fin 2 ↦ (ρ : ℂ))ᴴ := by
  apply Matrix.ext
  intro s t
  change (pairRows c *ᵥ fun j ↦ star (pairRows c t j)) s = _
  rw [pairRows_mulVec, diagonal_mul, conjTranspose_apply, diagonal_apply]
  by_cases h : t = s
  · subst t
    simp only [pairRows, Matrix.of_apply, ite_true, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, hρ, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · simp [pairRows, h]

/-- Joint law in `bias:eq:pairedprojection`. The two complex projections have
the same scale. A zero coefficient vector gives the zero pair. -/
theorem pairedProjection_law (c : α → ℂ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      (law (Fin 2 × α)).map (fun x s ↦ ∑ i, c i * coordinate (s, i) x) =
        (law (Fin 2)).map (fun z s ↦ (ρ : ℂ) * coordinate s z) := by
  classical
  let ρ := Real.sqrt (∑ i, ‖c i‖ ^ 2)
  refine ⟨ρ, Real.sqrt_nonneg _, ?_⟩
  have h := ReadoutBorn.seedGaussian_map_eq_of_gram_eq _ _
    (pairRows_gram c ρ (Real.sq_sqrt (by positivity)))
  have hx (x : Sample (Fin 2 × α)) :
      (fun s ↦ ∑ i, c i * coordinate (s, i) x) = pairRows c *ᵥ fun j ↦ coordinate j x :=
    funext fun s ↦ (pairRows_mulVec c (fun j ↦ coordinate j x) s).symm
  have hz (z : Sample (Fin 2)) :
      (fun s ↦ (ρ : ℂ) * coordinate s z) =
        diagonal (fun _ : Fin 2 ↦ (ρ : ℂ)) *ᵥ fun s ↦ coordinate s z :=
    funext fun s ↦ (mulVec_diagonal (fun _ : Fin 2 ↦ (ρ : ℂ)) (fun i ↦ coordinate i z) s).symm
  rw [funext hx, funext hz, pairMatrix_law, pairMatrix_law, h]

private def rotationRows (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun s j ↦ if s = 1 ∧ j = 1 then -(r : ℂ) / 2 else (r : ℂ) / 2

private theorem rotationRows_gram (r : ℝ) :
    rotationRows r * (rotationRows r)ᴴ =
      diagonal (fun _ : Fin 2 ↦ ((r / Real.sqrt 2 : ℝ) : ℂ)) *
        (diagonal fun _ : Fin 2 ↦ ((r / Real.sqrt 2 : ℝ) : ℂ))ᴴ := by
  have h : ((r / Real.sqrt 2 : ℝ) : ℂ) * ((r / Real.sqrt 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 / 2 := by
    rw [← sq, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    simp
  apply Matrix.ext
  intro s t
  rw [diagonal_mul, conjTranspose_apply, diagonal_apply]
  fin_cases s <;> fin_cases t <;>
    simp [Matrix.mul_apply, rotationRows, Fin.sum_univ_two, map_ofNat,
      -Complex.ofReal_div, h] <;> ring

private theorem rotationPair_law (r : ℝ) :
    (law (Fin 2)).map (fun z ↦
      (((r : ℂ) * coordinate 0 z + (r : ℂ) * coordinate 1 z) / 2,
       ((r : ℂ) * coordinate 0 z - (r : ℂ) * coordinate 1 z) / 2)) =
      (law (Fin 2)).map (fun z ↦
        (((r / Real.sqrt 2 : ℝ) : ℂ) * coordinate 0 z,
         ((r / Real.sqrt 2 : ℝ) : ℂ) * coordinate 1 z)) := by
  let p (v : Fin 2 → ℂ) := (v 0, v 1)
  let D := diagonal (fun _ : Fin 2 ↦ ((r / Real.sqrt 2 : ℝ) : ℂ))
  have hp : Measurable p := by unfold p; fun_prop
  have hm (M : Matrix (Fin 2) (Fin 2) ℂ) :
      Measurable (fun z ↦ M *ᵥ fun j ↦ coordinate j z) := by
    apply Measurable.of_eval
    intro s
    simp_rw [Matrix.mulVec, dotProduct, coordinate_apply]
    fun_prop
  have heq : ((law (Fin 2)).map (fun z ↦ rotationRows r *ᵥ fun j ↦ coordinate j z)).map p =
      ((law (Fin 2)).map (fun z ↦ D *ᵥ fun j ↦ coordinate j z)).map p := by
    rw [pairMatrix_law, pairMatrix_law,
      ReadoutBorn.seedGaussian_map_eq_of_gram_eq _ _ (rotationRows_gram r)]
  rw [Measure.map_map hp (hm _), Measure.map_map hp (hm _)] at heq
  refine Eq.trans ?_ (heq.trans ?_)
  · congr 1
    funext z
    apply Prod.ext <;> simp [p, rotationRows, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [p, Function.comp_def, D]

/-- The half-sum and half-difference in the physical basis have the same
joint law as two independent standard circular coordinates with a common scale. -/
theorem rotatedProjection_law (c : α → ℂ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      (law (Fin 2 × α)).map (fun x ↦
        (((∑ i, c i * coordinate (0, i) x) + (∑ i, c i * coordinate (1, i) x)) / 2,
         ((∑ i, c i * coordinate (0, i) x) - (∑ i, c i * coordinate (1, i) x)) / 2)) =
      (law (Fin 2)).map (fun z ↦ ((ρ : ℂ) * coordinate 0 z, (ρ : ℂ) * coordinate 1 z)) := by
  obtain ⟨r, hr, h⟩ := pairedProjection_law c
  refine ⟨r / Real.sqrt 2, by positivity, ?_⟩
  let f (v : Fin 2 → ℂ) := ((v 0 + v 1) / 2, (v 0 - v 1) / 2)
  have hf : Measurable f := by unfold f; fun_prop
  have hx : Measurable (fun (x : Sample (Fin 2 × α)) s ↦ ∑ i, c i * coordinate (s, i) x) := by
    simp_rw [coordinate_apply]
    fun_prop
  have hz : Measurable (fun (z : Sample (Fin 2)) s ↦ (r : ℂ) * coordinate s z) := by
    simp_rw [coordinate_apply]
    fun_prop
  have heq := congrArg (fun μ : Measure (Fin 2 → ℂ) ↦ μ.map f) h
  rw [Measure.map_map hf hx, Measure.map_map hf hz] at heq
  exact heq.trans (rotationPair_law r)

end PEPSProofs.BiasConstant
