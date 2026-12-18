import PEPSProofs.CheckerboardSevenRetainedJoint

/-! Lifting a positive linear comparison through the internal bond of a receiving dimer. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {A : X → Matrix I I ℂ} {B : Y → Matrix I I ℂ}
  {a b : ℕ}

/-- Conditional on both fresh Gaussian arrays, the dimer energy is a
positive real-linear test of all arriving legs together. -/
def receiver (w : Sample (Fin b × Fin 7)) (g : Sample (Fin a × (Fin 7 × I))) :
    Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun M := probe g (gaussianProbeMatrix w ⊗ₖ M) / 7
  map_add' M N := by rw [Matrix.kronecker_add, map_add, add_div]
  map_smul' c M := by
    rw [Matrix.kronecker_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc]

theorem receiver_pos (w : Sample (Fin b × Fin 7)) (g : Sample (Fin a × (Fin 7 × I)))
    (M : Matrix I I ℂ) (hM : M.PosSemidef) : 0 ≤ receiver w g M :=
  div_nonneg (probe_pos g _ ((gaussianProbeMatrix_posSemidef w).kronecker hM)) (by norm_num)

omit [DecidableEq I] in
theorem moment_rows (a b : ℕ) (hA : Measurable A) :
    TracedDimer.moment μ A (8 / 3) a b =
    ∫⁻ g, ∫⁻ w, ∫⁻ x, readoutInverseEnergy (8 / 3) (receiver w g (A x))
        ∂μ ∂law (Fin b × Fin 7) ∂law (Fin a × (Fin 7 × I)) := by
  have hm : Measurable (fun z : TracedDimer.Draw I X a b ↦
      readoutInverseEnergy (8 / 3) (TracedDimer.energy A z)) :=
    (measurable_readoutInverseEnergy _).comp
      (TracedDimer.measurable_energy (fun _ _ ↦ hA.eval_matrix))
  unfold TracedDimer.moment
  rw [lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr
  intro g
  exact lintegral_prod _ (hm.comp measurable_prodMk_right).aemeasurable

theorem lift_dimer (a b : ℕ) (hA : Measurable A) (hB : Measurable B)
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ E : Matrix I I ℂ →ₗ[ℝ] ℝ, (∀ M, M.PosSemidef → 0 ≤ E M) →
      (∫⁻ x, readoutInverseEnergy (8 / 3) (E (A x)) ∂μ) ≤
      c * ∫⁻ y, readoutInverseEnergy (8 / 3) (E (B y)) ∂ν) :
    TracedDimer.moment μ A (8 / 3) a b ≤ c * TracedDimer.moment ν B (8 / 3) a b := by
  rw [moment_rows a b hA, moment_rows a b hB, ← lintegral_const_mul' c _ hc]
  apply lintegral_mono
  intro g
  dsimp only
  rw [← lintegral_const_mul' c _ hc]
  exact lintegral_mono fun w ↦ h (receiver w g) (receiver_pos w g)

theorem one_moment (ha : 0 < a) (hb : 0 < b) :
    TracedDimer.moment (law (Leg 7)) donorDensity (8 / 3) a b =
      TracedDimer.dimerMoment a b 1 :=
  TracedDimer.moment_eq (by norm_num) ha hb (fun _ _ ↦ measurable_donor.eval_matrix)
    donor_pos (donor_trace (by decide))

theorem pair_moment (ha : 0 < a) (hb : 0 < b) :
    TracedDimer.moment ((law (Leg 7)).prod (law (Leg 7))) pair (8 / 3) a b =
      TracedDimer.dimerMoment a b 2 :=
  TracedDimer.moment_eq (by norm_num) ha hb pair_entry
    (fun z ↦ (donor_pos z.1).kronecker (donor_pos z.2)) (pair_trace (by decide))

/-- A native white singleton feeds a dimer, including at 7 by 14. -/
theorem white_to_dimer (j : Fin 3) (ha : 0 < a) (hb : 0 < b) :
    TracedDimer.moment (law (Fin (rest j) × Leg 7)) (incoming (white j)) (8 / 3) a b ≤
      price (whiteBlock j) 0 * TracedDimer.dimerMoment a b 1 := by
  rw [← one_moment ha hb]
  refine lift_dimer a b (measurable_incoming _) measurable_donor ENNReal.ofReal_ne_top ?_
  intro E hE
  have h := sender_bound (white j) (by norm_num : (1 : ℝ) ≤ 8 / 3) E hE
  simp only [show (white j).weight = fun _ ↦ 1 from rfl, one_mul] at h
  exact h.trans (mul_le_mul_left (white_price j) _)

abbrev DoubleDraw (j k : Fin 3) := Draw 7 (rest j) × Draw 7 (rest k)
abbrev doubleLaw (j k : Fin 3) :=
  (law (Fin (rest j) × Leg 7)).prod (law (Fin (rest k) × Leg 7))

def both (j k : Fin 3) (x : DoubleDraw j k) :=
  incoming (white j) x.1 ⊗ₖ incoming (white k) x.2

theorem measurable_both (j k : Fin 3) : Measurable (both j k) :=
  measurable_tensor ((measurable_incoming _).comp measurable_fst)
    ((measurable_incoming _).comp measurable_snd)

theorem measurable_twins : Measurable (pair (D := 7)) :=
  measurable_tensor (measurable_donor.comp measurable_fst) (measurable_donor.comp measurable_snd)

theorem both_linear (j k : Fin 3) (E : Joint 7 →ₗ[ℝ] ℝ)
    (hE : ∀ M, M.PosSemidef → 0 ≤ E M) :
    (∫⁻ x, readoutInverseEnergy (8 / 3) (E (both j k x)) ∂doubleLaw j k) ≤
      price (whiteBlock j) 0 * price (whiteBlock k) 0 *
        ∫⁻ y, readoutInverseEnergy (8 / 3) (E (pair y)) ∂(law (Leg 7)).prod (law (Leg 7)) := by
  have hm : Measurable (fun x ↦ readoutInverseEnergy (8 / 3) (E (both j k x))) :=
    (measurable_readoutInverseEnergy _).comp (E.continuous_of_finiteDimensional.measurable.comp
      (measurable_both j k))
  have hn : Measurable (fun y ↦ readoutInverseEnergy (8 / 3) (E (pair y))) :=
    (measurable_readoutInverseEnergy _).comp (E.continuous_of_finiteDimensional.measurable.comp
      measurable_twins)
  rw [lintegral_prod_symm _ hm.aemeasurable, lintegral_prod _ hn.aemeasurable]
  have h := two_bound (white j) (white k) E hE (by norm_num : (1 : ℝ) ≤ 8 / 3)
  simp only [show (white j).weight = fun _ ↦ 1 from rfl,
    show (white k).weight = fun _ ↦ 1 from rfl, one_mul] at h
  exact h.trans (mul_le_mul_left (mul_le_mul' (white_price j) (white_price k)) _)

theorem both_to_dimer (j k : Fin 3) (ha : 0 < a) (hb : 0 < b) :
    TracedDimer.moment (doubleLaw j k) (both j k) (8 / 3) a b ≤
      price (whiteBlock j) 0 * price (whiteBlock k) 0 * TracedDimer.dimerMoment a b 2 := by
  rw [← pair_moment ha hb]
  exact lift_dimer a b (measurable_both j k) measurable_twins
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (both_linear j k)

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
