import PEPSProofs.CheckerboardSevenFanCost

/-! Averaging the fresh sending block keeps all invariant weights inside its cost. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → O → B × Fin D → ℂ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {ψ : Y → Bundle B J D} {w : Y → ℝ≥0∞}

theorem measurable_moment {K R : Type*} [Fintype K] [Fintype R]
    {T : X → O → K → ℂ} (hT : ∀ o k, Measurable (fun x ↦ T x o k)) (r : ℝ) :
    Measurable (moment (R := R) μ T r) := by
  have hm : Measurable (fun p : Input K R × X ↦ readoutInverseEnergy r (energy (T p.2) p.1)) :=
    measurable_joint (fun o k ↦ (hT o k).comp measurable_snd) measurable_fst r
  exact hm.lintegral_prod_right'

theorem measurable_weighted (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (hw : Measurable w) (hψ : Measurable ψ) (r : ℝ) :
    Measurable (fun t : Rotation D × Y ↦ w t.2 * moment μ A r (spin t.1 (ψ t.2))) := by
  let g : Rotation D × Y → Rotation D × Bundle B J D := fun t ↦ (t.1, ψ t.2)
  have hg : Measurable g := measurable_fst.prodMk (hψ.comp measurable_snd)
  let F : Rotation D × Bundle B J D → Input (B × Fin D) (Fin 2 × J) := fun t ↦ spin t.1 t.2
  change Measurable ((w ∘ Prod.snd) * (moment μ A r ∘ F ∘ g))
  exact (hw.comp measurable_snd).mul
    ((measurable_moment hA r).comp (continuous_spin.measurable.comp hg))

omit [SFinite ν] in
theorem spin_invariant (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (hw : Measurable w) (hψ : Measurable ψ) (r : ℝ) (U : Rotation D)
    {T : Y → Y} (hT : MeasurePreserving T ν ν)
    (hcov : ∀ y, spin 1 (ψ (T y)) = spin U (ψ y))
    (hfix : ∀ y, w (T y) = w y) :
    (∫⁻ y, w y * moment μ A r (spin U (ψ y)) ∂ν) =
      ∫⁻ y, w y * moment μ A r (spin 1 (ψ y)) ∂ν := by
  have hm : Measurable (fun y ↦ w y * moment μ A r (spin 1 (ψ y))) :=
    (measurable_weighted hA hw hψ r).comp (measurable_const.prodMk measurable_id)
  rw [← hT.lintegral_comp hm]
  exact lintegral_congr fun y ↦ by rw [hfix, hcov]

theorem insert_haar (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (hw : Measurable w) (hψ : Measurable ψ)
    (T : Rotation D → Y → Y) (hT : ∀ U, MeasurePreserving (T U) ν ν)
    (hcov : ∀ U y, spin 1 (ψ (T U y)) = spin U (ψ y))
    (hfix : ∀ U y, w (T U y) = w y) (r : ℝ) :
    (∫⁻ y, w y * moment μ A r (spin 1 (ψ y)) ∂ν) =
      ∫⁻ y, w y * rotor μ A r (ψ y) ∂ν := by
  calc
    _ = ∫⁻ U, ∫⁻ y, w y * moment μ A r (spin U (ψ y)) ∂ν ∂unitaryHaar (Leg D) := by
      have he (U : Rotation D) := spin_invariant (μ := μ) hA hw hψ r U (hT U) (hcov U) (hfix U)
      simp only [he, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ y, ∫⁻ U, w y * moment μ A r (spin U (ψ y)) ∂unitaryHaar (Leg D) ∂ν :=
      lintegral_lintegral_swap (measurable_weighted hA hw hψ r).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact lintegral_const_mul _ (measurable_spin_test hA (ψ y) r).lintegral_prod_right'

/-- The unprocessed kernel and the new donor do not depend on the sender.
The scalar weight and its dependence on the sender are kept in the first factor. -/
theorem weighted_transfer (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (hw : Measurable w) (hψ : Measurable ψ)
    (T : Rotation D → Y → Y) (hT : ∀ U, MeasurePreserving (T U) ν ν)
    (hcov : ∀ U y, spin 1 (ψ (T U y)) = spin U (ψ y))
    (hfix : ∀ U y, w (T U y) = w y)
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0∞} (hk : K ≠ 0)
    (hu : ∀ v : Bundle B J D, ‖v‖ = 1 → rotor μ A r v ≤ K) :
    (∫⁻ y, w y * moment μ A r (spin 1 (ψ y)) ∂ν) ≤
      (∫⁻ y, w y * readoutInverseEnergy r (‖ψ y‖ ^ 2) ∂ν) * K := by
  have hm : Measurable (fun y ↦ w y * readoutInverseEnergy r (‖ψ y‖ ^ 2)) :=
    hw.mul ((measurable_readoutInverseEnergy r).comp (hψ.norm.pow_const 2))
  rw [insert_haar hA hw hψ T hT hcov hfix, ← lintegral_mul_const K hm]
  refine lintegral_mono fun y ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_right (rotor_cost hA hr hk hu (ψ y)) _

end PEPSProofs.ReadoutBorn.SevenBoundary
