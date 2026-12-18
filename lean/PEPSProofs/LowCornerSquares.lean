import PEPSProofs.LowCornerRoot

/-! Integrability and averaging of the two normalized squares.
The mixed ratio is dominated by their sum before interchanging integrals. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate Kronecker ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection boundaryHaar
  boundaryRotatedObservable boundaryFactor)
open FrontierTracelessBasis (Direction numberedObservable)

variable {D k : ℕ} (es : List (Endpoint D)) {I : Type*} [Fintype I] [NeZero k]

def energy (A : Joint es I) := ∫ U, spectatorEnergy es A U ∂boundaryHaar es

omit [NeZero k] in
theorem energy_nonneg (A : Joint es I) : 0 ≤ energy es A := by
  exact integral_nonneg (spectatorEnergy_nonneg es A)

theorem first_average (A : Joint es I) {z : Sample (Fin k × I) → ℝ}
    (hz : Measurable z) {c : ℝ}
    (hb : ∀ B : Matrix I I ℂ,
      Integrable (fun g ↦ ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / z g ^ 2)
        (law (Fin k × I)) ∧
      (∫ g, ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / z g ^ 2 ∂law (Fin k × I)) ≤ c * ‖B‖ ^ 2) :
    let f (q : Draw es k I) := square es A q.1 q.2 / z q.2 ^ 2
    Integrable f (drawLaw es k I) ∧ (∫ q, f q ∂drawLaw es k I) ≤ c * energy es A := by
  intro f
  have hm : Measurable f :=
    (square_measurable es measurable_fst measurable_snd A).div ((hz.comp measurable_snd).pow_const 2)
  have hn (p) : 0 ≤ f p := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hi : Integrable (spectatorEnergy es A) (boundaryHaar es) :=
    checkerboardSpectator_energy_integrable es A
  rw [energy, ← integral_const_mul]
  apply prod_upper hm hn (hi.const_mul c)
  refine ae_of_all _ fun U ↦ ?_
  simp only [f, square, projected, Finset.sum_div, spectatorEnergy, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun a _ ↦ (hb _).1), ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ (hb _).1]
  exact Finset.sum_le_sum fun a _ ↦ (hb _).2

theorem second_average [DecidableEq I] {S : Joint es I} (hs : S.PosSemidef)
    {d : Sample (Fin k × I) → ℝ} (hd : Measurable d) {c : ℝ}
    (z : Sample (Fin k × I) → ℝ)
    (hz : ∀ g, z g = (deletionRowOutput (partialTraceRight S) g).trace.re)
    (hi : Integrable (fun g ↦ d g ^ 2 / z g ^ 2) (law (Fin k × I)))
    (hb : (∫ g, d g ^ 2 / z g ^ 2 ∂law (Fin k × I)) ≤ c) :
    let f (q : Draw es k I) := d q.2 ^ 2 * square es S q.1 q.2 / z q.2 ^ 4
    Integrable f (drawLaw es k I) ∧
      (∫ q, f q ∂drawLaw es k I) ≤ boundaryFactor es * c := by
  intro f
  have hz' : Measurable z := by rw [funext hz]; exact cbSigned_measurable_trace _
  have hm : Measurable f :=
    (((hd.comp measurable_snd).pow_const 2).mul (square_measurable es measurable_fst measurable_snd S)).div
      ((hz'.comp measurable_snd).pow_const 4)
  have hn (p) : 0 ≤ f p := div_nonneg
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  have hh := FrontierHaar.boundaryFactor_nonneg es
  suffices h : Integrable f (drawLaw es k I) ∧ (∫ q, f q ∂drawLaw es k I) ≤
      ∫ g, boundaryFactor es * (d g ^ 2 / z g ^ 2) ∂law (Fin k × I) by
    rw [integral_const_mul] at h
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hb hh)⟩
  apply prod_upper_swap hm hn (hi.const_mul _)
  refine ae_of_all _ fun g ↦ ?_
  have ha : Integrable (fun U ↦ square es S U g) (boundaryHaar es) ∧
      (∫ U, square es S U g ∂boundaryHaar es) ≤ boundaryFactor es * z g ^ 2 := by
    rw [hz]
    exact mixed_second_bound es S hs g
  refine ⟨(ha.1.const_mul (d g ^ 2)).div_const (z g ^ 4), ?_⟩
  dsimp only [f]
  rw [integral_div, integral_const_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha.2 (sq_nonneg _))
    (by positivity : 0 ≤ z g ^ 4)).trans_eq ?_
  by_cases h : z g = 0
  · simp [h]
  field_simp

theorem signed_average {E : Matrix I I ℂ} (he : E.IsHermitian) {A S : Joint es I}
    (ha : A.IsHermitian) (hs : S.IsHermitian)
    {z : Sample (Fin k × I) → ℝ} (hz : Measurable z) {x y b : ℝ} :
    let μ := drawLaw es k I
    let d (g : Sample (Fin k × I)) := (deletionRowOutput E g).trace.re
    let F (q : Draw es k I) := square es A q.1 q.2 / z q.2 ^ 2
    let G (q : Draw es k I) := d q.2 ^ 2 * square es S q.1 q.2 / z q.2 ^ 4
    let H (q : Draw es k I) := cbSigned_numerator es E A S q.1 q.2 / z q.2 ^ 3
    let L (q : Draw es k I) := slope es A S q.1 q.2 (z q.2) (d q.2)
    (Integrable F μ ∧ (∫ q, F q ∂μ) ≤ x) →
    (Integrable G μ ∧ (∫ q, G q ∂μ) ≤ y) →
    (Integrable H μ → |∫ q, H q ∂μ| ≤ b) →
    Integrable L μ ∧ (∫ q, L q ∂μ) ≤ x + y + 2 * b := by
  intro μ d F G H L hF hG hH
  have hm : Measurable H :=
    (numerator_measurable es measurable_fst measurable_snd he A S).div ((hz.comp measurable_snd).pow_const 3)
  have hp (q) : L q = F q + G q - 2 * H q ∧ |H q| ≤ F q + G q :=
    slope_signed es he ha hs q.1 q.2 _
  have h₁ : Integrable (fun q ↦ F q + G q) μ := hF.1.add hG.1
  have h₂ : Integrable H μ := h₁.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (hp q).2)
  rw [show L = fun q ↦ F q + G q - 2 * H q from funext fun q ↦ (hp q).1]
  refine ⟨h₁.sub (h₂.const_mul 2), ?_⟩
  rw [integral_sub h₁ (h₂.const_mul 2), integral_add hF.1 hG.1, integral_const_mul]
  linarith only [hF.2, hG.2, (abs_le.mp (hH h₂)).1]

omit [NeZero k] in
theorem price_eq (E : Matrix I I ℂ) (A : Joint es I) :
    cbSigned_price es k E A =
      (1 - 1 / (k : ℝ) ^ 2) / k * Real.sqrt (energy es A * boundaryFactor es * frobeniusNormSq E) := by
  rw [Real.sqrt_mul (mul_nonneg (energy_nonneg es A) (FrontierHaar.boundaryFactor_nonneg es)),
    Real.sqrt_mul (energy_nonneg es A), one_div]
  change (1 - ((k : ℝ) ^ 2)⁻¹) / k * Real.sqrt (frobeniusNormSq E) *
    (Real.sqrt (energy es A) * Real.sqrt (boundaryFactor es)) = _
  ring

omit [NeZero k] in
theorem price_charge (E : Matrix I I ℂ) (A : Joint es I) {m : ℝ} (hm : 0 ≤ m) :
    (1 - 1 / (k : ℝ) ^ 2) * m * energy es A +
      boundaryFactor es * ((1 + 2 / (k : ℝ)) / k * m * ‖E‖ ^ 2) +
      2 * (cbSigned_price es k E A * (7 / 6) * m) =
    charge k 1 (boundaryFactor es) (m * energy es A) (m * frobeniusNormSq E) := by
  rw [charge_scale hm, price_eq]
  unfold charge frobeniusNormSq
  ring

end PEPSProofs.LowCorner
