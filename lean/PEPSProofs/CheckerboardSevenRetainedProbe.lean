import PEPSProofs.CheckerboardSevenTwoGiftEndpoint
import PEPSProofs.CheckerboardSevenRetainedFactor
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientAngular

/-! The extended inverse agrees almost surely with the native Gaussian price. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D a : ℕ} {I : Type*} [Fintype I]

def probe (g : Sample (Fin a × I)) : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun M := gaussianProbeTrace M g
  map_add' M N := by
    rw [gaussianProbeTrace, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    rfl
  map_smul' c M := by
    rw [gaussianProbeTrace, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rfl

theorem probe_pos [DecidableEq I] (g : Sample (Fin a × I)) (M : Matrix I I ℂ)
    (hM : M.PosSemidef) : 0 ≤ probe g M :=
  (Complex.nonneg_iff.mp (hM.trace_mul_nonneg (gaussianProbeMatrix_posSemidef g))).1

theorem donor_pos (y : Sample (Leg D)) : (donorDensity y).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (donorMatrix y)
  exact (smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg).posSemidef

theorem donor_trace (hD : 0 < D) : ∀ᵐ y ∂law (Leg D), (donorDensity y).trace = 1 := by
  have hp := (oppositeDonorSample_measurePreserving D).quasiMeasurePreserving.ae
    (gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) hD)
  filter_upwards [hp] with y hy
  have h := normalizedGaussianWishart_trace (oppositeDonorSample D y) hy
  rw [← donor_opposite_gram_eq_wishart hD, traceNormalized, Matrix.trace_smul,
    Matrix.trace_mul_comm (donorMatrix y)ᴴ] at h
  rw [donorDensity, traceNormalized, Matrix.trace_smul]
  exact h

theorem inverse_probe_eq [DecidableEq I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {A : Ω → Matrix I I ℂ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j))
    (hp : ∀ y, (A y).PosSemidef) (ht : ∀ᵐ y ∂μ, (A y).trace = 1)
    {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    (∫⁻ g, ∫⁻ y, readoutInverseEnergy r (probe g (A y)) ∂μ ∂law (Fin a × I)) =
    ∫⁻ z, ENNReal.ofReal (gaussianProbeTrace (A z.1) z.2 ^ (-r))
        ∂μ.prod (law (Fin a × I)) := by
  have hm : Measurable (fun z : Ω × Sample (Fin a × I) ↦
      readoutInverseEnergy r (gaussianProbeTrace (A z.1) z.2)) :=
    (measurable_readoutInverseEnergy r).comp (measurable_probeTrace_joint hA)
  refine (lintegral_prod_symm _ hm.aemeasurable).symm.trans ?_
  have hrm : Measurable (fun z : Ω × Sample (Fin a × I) ↦
      ENNReal.ofReal (gaussianProbeTrace (A z.1) z.2 ^ (-r))) :=
    ((measurable_probeTrace_joint hA).pow_const _).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hrm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ht] with y hy
  apply lintegral_congr_ae
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos ha (A y) (hp y) hy] with g hg
  exact readoutInverseEnergy_of_pos hr hg

theorem one_probe (i : Fin 3) (hi : i.val ≤ 1) :
    let b : CheckerboardSevenBlock := .inl i
    (∫⁻ g, ∫⁻ y, readoutInverseEnergy (8 / 3) (probe g (donorDensity y)) ∂law (Leg 7)
        ∂law (Fin b.rows × Fin 7)) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint b 1 : ℝ) := by
  intro b
  have ha : 0 < b.rows := by
    change 0 < 1 * 7 ^ (i.val + 2)
    positivity
  refine (inverse_probe_eq (A := donorDensity) (fun _ _ ↦ measurable_donor.eval_matrix)
    donor_pos (donor_trace (by decide : 0 < 7)) (by norm_num : (0 : ℝ) ≤ 8 / 3) ha).trans_le ?_
  exact native_singleGift_endpoint i hi

abbrev Twins (D : ℕ) := Sample (Leg D) × Sample (Leg D)

def pair (z : Twins D) := donorDensity z.1 ⊗ₖ donorDensity z.2

theorem pair_entry (i j : Fin D × Fin D) : Measurable (fun z : Twins D ↦ pair z i j) := by
  simp only [pair]
  exact (measurable_donor.comp measurable_fst).eval_matrix.mul
    (measurable_donor.comp measurable_snd).eval_matrix

theorem pair_trace (hD : 0 < D) :
    ∀ᵐ z ∂(law (Leg D)).prod (law (Leg D)), (pair z).trace = 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (donor_trace hD),
    Measure.quasiMeasurePreserving_snd.ae (donor_trace hD)] with z h₁ h₂
  rw [pair, Matrix.trace_kronecker, h₁, h₂, one_mul]

theorem pair_eval (g : Sample (Fin a × (Fin D × Fin D))) :
    Measurable (fun z : Twins D ↦ probe g (pair z)) := by
  have hp : Measurable (pair (D := D)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ pair_entry i j
  exact (probe g).continuous_of_finiteDimensional.measurable.comp hp

theorem two_probe :
    (∫⁻ g, ∫⁻ y, ∫⁻ z, readoutInverseEnergy (8 / 3)
        (probe g (donorDensity y ⊗ₖ donorDensity z)) ∂law (Leg 7) ∂law (Leg 7)
      ∂law (Fin 49 × (Fin 7 × Fin 7))) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl 0) 2 : ℝ) := by
  have h := inverse_probe_eq (A := pair) pair_entry
    (fun z ↦ (donor_pos z.1).kronecker (donor_pos z.2)) (pair_trace (by decide : 0 < 7))
    (by norm_num : (0 : ℝ) ≤ 8 / 3) (by decide : 0 < 49)
  refine le_trans (le_of_eq ?_) (h.trans_le native_twoGift_endpoint)
  apply lintegral_congr
  intro g
  exact (lintegral_prod _ ((measurable_readoutInverseEnergy _).comp (pair_eval g)).aemeasurable).symm

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
