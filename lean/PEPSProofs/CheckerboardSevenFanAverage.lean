import PEPSProofs.CheckerboardSevenFanReadout

/-! Average only the retained directions, then split all other outgoing edges. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → O → B × Fin D → ℂ}

theorem measurable_joint {K R : Type*} [Fintype K] [Fintype R]
    {Y : Type*} [MeasurableSpace Y] {T : Y → O → K → ℂ} {v : Y → Input K R}
    (hT : ∀ o k, Measurable (fun y ↦ T y o k)) (hv : Measurable v) (r : ℝ) :
    Measurable (fun y ↦ readoutInverseEnergy r (energy (T y) (v y))) := by
  simp_rw [energy_eq]
  apply (measurable_readoutInverseEnergy r).comp
  refine Finset.measurable_fun_sum _ fun o _ ↦ Finset.measurable_fun_sum _ fun t _ ↦ ?_
  apply Measurable.pow_const
  apply Measurable.norm
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : K × R ↦ ℂ) (k,t)).measurable.comp hv).mul (hT o k)

theorem measurable_spin_test (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (ψ : Bundle B J D) (r : ℝ) :
    Measurable (fun t : Rotation D × X ↦ readoutInverseEnergy r (energy (A t.2) (spin t.1 ψ))) := by
  exact measurable_joint (fun o b ↦ (hA o b).comp measurable_snd)
    (continuous_spin.measurable.comp (measurable_fst.prodMk measurable_const)) r

def rotor (μ : Measure X) (A : X → O → B × Fin D → ℂ) (r : ℝ) (ψ : Bundle B J D) :=
  ∫⁻ U, moment μ A r (spin U ψ) ∂unitaryHaar (Leg D)

def delivered (μ : Measure X) (A : X → O → B × Fin D → ℂ) (r : ℝ) (b : B) :=
  ∫⁻ x, ∫⁻ y, readoutInverseEnergy r (readBond (atLabel (A x) b) (donorDensity y))
    ∂law (Leg D) ∂μ

theorem rotor_last (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    {r : ℝ} (hr : 1 ≤ r) (ψ : Bundle B J D) (hψ : ‖ψ‖ = 1)
    (b : B) (hb : ∀ t, live ψ t → t = b) :
    rotor μ A r ψ ≤ delivered μ A r b := by
  unfold rotor moment
  refine (lintegral_lintegral_swap (measurable_spin_test hA ψ r).aemeasurable).trans_le ?_
  exact lintegral_mono fun x ↦ spin_haar ψ hψ b hb (A x) hr

variable [Fintype I] {L : Type*} [Fintype L]

theorem rotor_one (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (f : B → I)
    (r : ℝ) (ψ : Bundle B J D) (hψ : ‖ψ‖ = 1)
    (h : ∀ v : Input (B × Fin D) (Fin 2 × J), ‖v‖ = 1 → moment μ A r v ≤
      ∑ i, ENNReal.ofReal (weight (fun t ↦ f t.1) v i) *
        moment μ A r (slice (fun t ↦ f t.1) v i)) :
    rotor μ A r ψ ≤ ∑ i, ENNReal.ofReal (weight f ψ i) * rotor μ A r (slice f ψ i) := by
  refine integrate_sum (unitaryHaar (Leg D)) _ _
    (fun i U ↦ moment μ A r (spin U (slice f ψ i))) ?_ ?_
  · exact fun i ↦ (measurable_spin_test hA (slice f ψ i) r).lintegral_prod_right'
  intro U
  simpa only [spin_weight, spin_slice] using h (spin U ψ) ((spin_norm U ψ).trans hψ)

/-- Any fixed auxiliary state may remain in the kernel A. Only the selected
unmarked labels must give disjoint slices. The resulting donor is independent
of the unprocessed sample and of the choice of the original unit bundle. -/
theorem rotor_bound (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (lab : L → B → I) (hinj : ∀ b b', (∀ l, lab l b = lab l b') → b = b')
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0∞}
    (hs : ∀ l (v : Input (B × Fin D) (Fin 2 × J)), ‖v‖ = 1 → moment μ A r v ≤
      ∑ i, ENNReal.ofReal (weight (fun t ↦ lab l t.1) v i) *
        moment μ A r (slice (fun t ↦ lab l t.1) v i))
    (hK : ∀ b, delivered μ A r b ≤ K)
    (ψ : Bundle B J D) (hψ : ‖ψ‖ = 1) : rotor μ A r ψ ≤ K := by
  exact split_all lab hinj (rotor μ A r) K
    (fun l v hv ↦ rotor_one hA (lab l) r v hv (hs l))
    (fun v hv b hb ↦ (rotor_last hA hr v hv b hb).trans (hK b)) ψ hψ

end PEPSProofs.ReadoutBorn.SevenBoundary
