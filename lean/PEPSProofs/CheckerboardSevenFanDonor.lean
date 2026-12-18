import PEPSProofs.CheckerboardSevenFanGraph

/-! Write the independent donated density as a fresh unit input to the next step. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → O → B × Fin D → ℂ}

def linkMatrix (y : Sample (Leg D)) : Matrix (Fin D) (Fin 2) ℂ :=
  (Real.sqrt (donorMatrix y * (donorMatrix y)ᴴ).trace.re)⁻¹ • donorMatrix y

def link (y : Sample (Leg D)) : Input (Fin D) (Fin 2) :=
  WithLp.toLp 2 fun t ↦ linkMatrix y t.1 t.2

theorem link_gram (y : Sample (Leg D)) :
    linkMatrix y * (linkMatrix y)ᴴ = donorDensity y := by
  have hn := (Complex.nonneg_iff.mp
    (posSemidef_self_mul_conjTranspose (donorMatrix y)).trace_nonneg).1
  simp only [linkMatrix, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, inv_pow, Real.sq_sqrt hn, donorDensity, traceNormalized]

theorem link_norm (y : Sample (Leg D)) : ‖link y‖ ^ 2 = (donorDensity y).trace.re := by
  rw [← link_gram, Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem link_unit (hD : 0 < D) : ∀ᵐ y ∂law (Leg D), ‖link y‖ = 1 := by
  filter_upwards [donor_trace hD] with y hy
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, link_norm, hy, Complex.one_re, one_pow]

theorem measurable_link : Measurable (link (D := D)) := by
  have h (i : Fin D) (j : Fin 2) : Measurable (fun y : Sample (Leg D) ↦ donorMatrix y i j) := by
    simp only [donorMatrix, coordinate_apply]
    fun_prop
  have ht : Measurable (fun y : Sample (Leg D) ↦ (donorMatrix y * (donorMatrix y)ᴴ).trace.re) := by
    apply Complex.continuous_re.measurable.comp
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
      (h i j).mul (continuous_star.measurable.comp (h i j))
  unfold link
  apply (PiLp.continuous_toLp 2 (fun _ : Fin D × Fin 2 ↦ ℂ)).measurable.comp
  exact Measurable.of_eval fun t ↦ (ht.sqrt.inv).smul (h t.1 t.2)

theorem link_read (T : Matrix O (Fin D) ℂ) (y : Sample (Leg D)) :
    readBond T (donorDensity y) = energy (fun o d ↦ T o d) (link y) := by
  rw [← link_gram, readBond_gram, energy_eq]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  congr 2
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

omit [Fintype B] in
theorem delivered_link (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (b : B) (r : ℝ) :
    delivered μ A r b =
      ∫⁻ y, moment μ (fun x o d ↦ atLabel (A x) b o d) r (link y) ∂law (Leg D) := by
  unfold delivered
  refine (lintegral_lintegral_swap (measurable_delivery hA b r).aemeasurable).trans ?_
  unfold moment
  simp_rw [link_read]

variable {P Q : Type*} [Fintype P] [Fintype Q]

theorem attach_unit (hD : 0 < D) (φ : Input P Q) (hφ : ‖φ‖ = 1) :
    ∀ᵐ y ∂law (Leg D), ‖attach φ (link y)‖ = 1 := by
  filter_upwards [link_unit hD] with y hy
  rw [attach_norm, hy, hφ, one_mul]

theorem measurable_attach (φ : Input P Q) :
    Measurable (fun y : Sample (Leg D) ↦ attach φ (link y)) := by
  unfold attach
  apply (PiLp.continuous_toLp 2 (fun _ : (Fin D × P) × (Fin 2 × Q) ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin D × Fin 2 ↦ ℂ)
    (t.1.1,t.2.1)).measurable.comp measurable_link).mul measurable_const

omit [Fintype B] in
theorem delivered_pending {T : X → O → (B × Fin D) × P → ℂ}
    (hT : ∀ o t, Measurable (fun x ↦ T x o t)) (φ : Input P Q) (b : B) (r : ℝ) :
    delivered μ (hold φ T) r b =
      ∫⁻ y, moment μ (fun x o t ↦ T x o ((b,t.1),t.2)) r (attach φ (link y)) ∂law (Leg D) := by
  rw [delivered_link (hold_measurable φ hT)]
  refine lintegral_congr fun y ↦ ?_
  exact hold_moment φ (fun x o t ↦ T x o ((b,t.1),t.2)) r (link y)

end PEPSProofs.ReadoutBorn.SevenBoundary
