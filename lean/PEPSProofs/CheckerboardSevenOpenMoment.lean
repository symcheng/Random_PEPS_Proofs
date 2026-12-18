import PEPSProofs.CheckerboardSevenOpenKernel

/-! Integrate the one-edge bound and iterate to deterministic open labels. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B O R X Y I : Type*} [Fintype B] [Fintype O] [Fintype R]
  [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [DecidableEq I]

def moment (μ : Measure X) (A : X → O → B → ℂ) (r : ℝ) (ψ : Input B R) :=
  ∫⁻ x, readoutInverseEnergy r (energy (A x) ψ) ∂μ

def columnMoment (μ : Measure X) (A : X → O → B → ℂ) (r : ℝ) (b : B) :=
  ∫⁻ x, readoutInverseEnergy r (∑ o, ‖A x o b‖ ^ 2) ∂μ

theorem moment_le_columns {L : Type*} [Fintype L]
    (μ : Measure X) (A : X → O → B → ℂ) (r : ℝ) (K : ℝ≥0∞)
    (lab : L → B → I) (hinj : ∀ b b', (∀ l, lab l b = lab l b') → b = b')
    (step : ∀ l (ψ : Input B R), ‖ψ‖ = 1 → moment μ A r ψ ≤
      ∑ i, ENNReal.ofReal (weight (lab l) ψ i) * moment μ A r (slice (lab l) ψ i))
    (hK : ∀ b, columnMoment μ A r b ≤ K)
    (ψ : Input B R) (hψ : ‖ψ‖ = 1) : moment μ A r ψ ≤ K := by
  refine split_all lab hinj _ K step ?_ ψ hψ
  intro φ hφ b hb
  simp only [moment, fun x ↦ column_energy (A x) hφ b hb]
  exact hK b

omit [DecidableEq I] in
theorem integrate_sum (μ : Measure X) (w : I → ℝ≥0∞) (F : X → ℝ≥0∞)
    (T : I → X → ℝ≥0∞) (hm : ∀ i, Measurable (T i))
    (h : ∀ x, F x ≤ ∑ i, w i * T i x) :
    (∫⁻ x, F x ∂μ) ≤ ∑ i, w i * ∫⁻ x, T i x ∂μ := by
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_finsetSum (f := fun i x ↦ w i * T i x) _ (fun i _ ↦ measurable_const.mul (hm i))]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (hm i)

theorem by_output (μ : Measure X) {A : X → O → B → ℂ}
    (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (f : B → I) (tag : O → I)
    (hs : ∀ x o b, f b ≠ tag o → A x o b = 0)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    moment μ A r ψ ≤ ∑ i, ENNReal.ofReal (weight f ψ i) * moment μ A r (slice f ψ i) := by
  exact integrate_sum μ _ _ (fun i x ↦ readoutInverseEnergy r (energy (A x) (slice f ψ i)))
    (fun i ↦ measurable_inverse hA _ r) (fun x ↦ inactive_bound f tag (A x) (hs x) hψ hr)

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  [SFinite ρ]

theorem moment_split {A : X → O → B → ℂ} (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    {e : Y × Z → X} (he : MeasurePreserving e (ν.prod ρ) μ) (r : ℝ) (ψ : Input B R) :
    moment μ A r ψ = ∫⁻ y, moment ρ (fun z ↦ A (e (y, z))) r ψ ∂ν := by
  unfold moment
  rw [← he.lintegral_comp (measurable_inverse hA ψ r)]
  exact lintegral_prod _ ((measurable_inverse hA ψ r).comp he.measurable).aemeasurable

theorem by_site {A : X → O → B → ℂ} (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    {e : Y × Z → X} (he : MeasurePreserving e (ν.prod ρ) μ)
    (f : B → I) (r : ℝ) (ψ : Input B R)
    (hs : ∀ y, moment ρ (fun z ↦ A (e (y, z))) r ψ ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) *
        moment ρ (fun z ↦ A (e (y, z))) r (slice f ψ i)) :
    moment μ A r ψ ≤ ∑ i, ENNReal.ofReal (weight f ψ i) * moment μ A r (slice f ψ i) := by
  simp_rw [moment_split hA he]
  refine integrate_sum _ _ _ _ ?_ hs
  intro i
  exact ((measurable_inverse hA (slice f ψ i) r).comp he.measurable).lintegral_prod_right'

end PEPSProofs.ReadoutBorn.SevenBoundary
