import PEPSProofs.CheckerboardSignedGraphPrice
import PEPSProofs.CheckerboardCurveFinite

/-! Integrability of the signed quotient from fourth inverse moments of the three traces. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open PEPSProofs.BiasConstant (AllMoments)
open FrontierParseval (readRight)
open scoped ComplexConjugate

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Fintype J] {k : ℕ}

theorem cbSigned_density_moments [DecidableEq I] {B : Ω → Matrix I I ℂ}
    (hm : Measurable B) (hp : ∀ ω, (B ω).PosSemidef) (ht : ∀ ω, (B ω).trace = 1)
    (i j : I) : AllMoments μ (fun ω ↦ B ω i j) := by
  have he : Measurable (fun ω ↦ B ω i j) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hm)
  intro p _
  apply MemLp.of_bound he.aestronglyMeasurable 1
  filter_upwards with ω
  have hb := checkerboard_sqrt_frobeniusNormSq_le_trace (B ω) (hp ω)
  rw [ht, Complex.one_re] at hb
  refine le_trans ?_ hb
  apply Real.le_sqrt_of_sq_le
  rw [frobeniusNormSq, Matrix.frobenius_norm_sq_eq_sum]
  exact le_trans (Finset.single_le_sum (f := fun b ↦ ‖B ω i b‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun a ↦ ∑ b, ‖B ω a b‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

theorem cbSigned_row_moments {g : Ω → Sample (Fin k × I)}
    (hg : MeasurePreserving g μ (law (Fin k × I))) {A : Ω → Matrix I I ℂ}
    (hA : ∀ i j, AllMoments μ (fun ω ↦ A ω i j)) (i j : Fin k) :
    AllMoments μ (fun ω ↦ deletionRowOutput (A ω) (g ω) i j) := by
  have h (a : I) : AllMoments μ (fun ω ↦ coordinate (i, a) (g ω)) :=
    fun p hp ↦ (memLp_coordinate _ p hp).comp_measurePreserving hg
  have hc (a : I) : AllMoments μ (fun ω ↦ conj (coordinate (j, a) (g ω))) :=
    fun p hp ↦ (memLp_conj_coordinate _ p hp).comp_measurePreserving hg
  simp only [deletionRowOutput, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    deletionGaussianRows, Complex.real_smul, Complex.star_def]
  refine AllMoments.mul (fun _ _ ↦ memLp_const _) (AllMoments.sum _ fun a _ ↦ ?_)
  exact AllMoments.mul (AllMoments.sum _ fun b _ ↦ (h b).mul (hA b a)) (hc a)

theorem cbSigned_cubic_moments [NeZero k] {g : Ω → Sample (Fin k × I)}
    (hg : MeasurePreserving g μ (law (Fin k × I))) {A B : Ω → Matrix (I × J) (I × J) ℂ}
    (hA : ∀ i j, AllMoments μ (fun ω ↦ A ω i j))
    (hB : ∀ i j, AllMoments μ (fun ω ↦ B ω i j)) (F : Matrix J J ℂ) :
    AllMoments μ (fun ω ↦ cbSigned_cubic (partialTraceRight (A ω - B ω))
      (readRight (A ω - B ω) F) (readRight (B ω) F) (g ω)) := by
  have hd (i j) : AllMoments μ (fun ω ↦ (A ω - B ω) i j) :=
    fun p hp ↦ (hA i j p hp).sub (hB i j p hp)
  have htr (i j) : AllMoments μ (fun ω ↦ partialTraceRight (A ω - B ω) i j) :=
    AllMoments.sum _ fun a _ ↦ hd (i, a) (j, a)
  have hs {C : Ω → Matrix (I × J) (I × J) ℂ}
      (hC : ∀ i j, AllMoments μ (fun ω ↦ C ω i j)) (i j : Fin k) :
      AllMoments μ (fun ω ↦ Matrix.tracelessPart (deletionRowOutput (readRight (C ω) F) (g ω)) i j) := by
    have he (u v) : AllMoments μ (fun ω ↦ readRight (C ω) F u v) := by
      simp only [FrontierParseval.readRight_apply]
      exact AllMoments.sum _ fun a _ ↦ AllMoments.sum _ fun b _ ↦
        (hC (u, a) (v, b)).mul (fun _ _ ↦ memLp_const _)
    have hr := cbSigned_row_moments hg he
    simp only [Matrix.tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    intro p hp
    exact (hr i j p hp).sub (((AllMoments.sum Finset.univ fun a _ ↦ hr a a) p hp).const_mul
      ((k : ℂ)⁻¹) |>.mul_const ((1 : Matrix (Fin k) (Fin k) ℂ) i j))
  simp only [cbSigned_cubic, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact AllMoments.mul (AllMoments.sum _ fun i _ ↦ cbSigned_row_moments hg htr i i)
    (AllMoments.sum _ fun i _ ↦ AllMoments.sum _ fun j _ ↦ (hs hd i j).mul (hs hB j i))

omit [IsProbabilityMeasure μ] in
theorem cbSigned_ratio_four {n a b d : Ω → ℝ}
    (hn : AllMoments μ n) (ha : Measurable a) (hb : Measurable b) (hd : Measurable d)
    (hi : Integrable (fun ω ↦ (a ω ^ 4)⁻¹) μ)
    (hj : Integrable (fun ω ↦ (b ω ^ 4)⁻¹) μ)
    (hl : Integrable (fun ω ↦ (d ω ^ 4)⁻¹) μ) :
    Integrable (fun ω ↦ n ω / (a ω * b ω * d ω)) μ := by
  have hm := (hn 1 (by simp)).aemeasurable
  have h₄ : Integrable (fun ω ↦ n ω ^ 4) μ := by
    simp_rw [show ∀ t : ℝ, t ^ 4 = t * t * (t * t) by intros; ring]
    exact memLp_one_iff_integrable.mp (((hn.mul hn).mul (hn.mul hn)) 1 (by simp))
  apply (((h₄.add hi).add hj).add hl).mono' (hm.div ((ha.mul hb).mul hd).aemeasurable).aestronglyMeasurable
  have he (x y z w : ℝ) : |x * (y * z * w)| ≤ x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (x * y + z * w), sq_nonneg (x * y - z * w),
      sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (z ^ 2 - w ^ 2), sq_nonneg (x ^ 2),
      sq_nonneg (y ^ 2), sq_nonneg (z ^ 2), sq_nonneg (w ^ 2)]
  filter_upwards with ω
  simpa only [Pi.mul_apply, Pi.div_apply, Pi.inv_apply, Pi.add_apply, Real.norm_eq_abs, div_eq_mul_inv, mul_inv, inv_pow] using
    he (n ω) (a ω)⁻¹ (b ω)⁻¹ (d ω)⁻¹

theorem cbSigned_cubic_sum_moments [NeZero k] [DecidableEq I] [DecidableEq J]
    {A B : Ω → Matrix (I × J) (I × J) ℂ}
    (hma : Measurable A) (hmb : Measurable B)
    (ha : ∀ ω, (A ω).PosSemidef ∧ (A ω).trace = 1)
    (hb : ∀ ω, (B ω).PosSemidef ∧ (B ω).trace = 1)
    {g : Ω → Sample (Fin k × I)} (hg : MeasurePreserving g μ (law (Fin k × I)))
    {L : Type*} [Fintype L] (F : L → Matrix J J ℂ) :
    AllMoments μ (fun ω ↦ (∑ j, cbSigned_cubic (partialTraceRight (A ω - B ω))
      (readRight (A ω - B ω) (F j)) (readRight (B ω) (F j)) (g ω)).re) := by
  have hA := cbSigned_density_moments (μ := μ) hma (fun ω ↦ (ha ω).1) (fun ω ↦ (ha ω).2)
  have hB := cbSigned_density_moments (μ := μ) hmb (fun ω ↦ (hb ω).1) (fun ω ↦ (hb ω).2)
  intro p hp
  exact (AllMoments.sum Finset.univ (fun j _ ↦ cbSigned_cubic_moments hg hA hB (F j)) p hp).re

omit [IsProbabilityMeasure μ] in
theorem cbSigned_probe_integrable [DecidableEq I] {k₀ : ℕ}
    {g : Ω → Sample (Fin k × I)} {g₀ : Ω → Sample (Fin k₀ × I)}
    (hg : MeasurePreserving g μ (law (Fin k × I)))
    (hg₀ : MeasurePreserving g₀ μ (law (Fin k₀ × I))) (hk : 4 < k) (hk₀ : 4 < k₀)
    (A A₀ A' : Matrix I I ℂ) (hA : A.PosSemidef) (hA₀ : A₀.PosSemidef) (hA' : A'.PosSemidef)
    (ha : A.trace = 1) (ha₀ : A₀.trace = 1) (ha' : A'.trace = 1)
    {n : Ω → ℝ} (hn : AllMoments μ n) :
    Integrable (fun ω ↦ n ω /
      (gaussianProbeTrace A (g ω) * gaussianProbeTrace A₀ (g₀ ω) * gaussianProbeTrace A' (g ω))) μ := by
  exact cbSigned_ratio_four hn ((measurable_gaussianProbeTrace A).comp hg.measurable)
    ((measurable_gaussianProbeTrace A₀).comp hg₀.measurable)
    ((measurable_gaussianProbeTrace A').comp hg.measurable)
    (hg.integrable_comp_of_integrable (gaussianProbeTrace_inverse_fourth hk A hA ha).1)
    (hg₀.integrable_comp_of_integrable (gaussianProbeTrace_inverse_fourth hk₀ A₀ hA₀ ha₀).1)
    (hg.integrable_comp_of_integrable (gaussianProbeTrace_inverse_fourth hk A' hA' ha').1)

end PEPSProofs.ReadoutBorn
