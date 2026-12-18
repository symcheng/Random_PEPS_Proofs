import PEPSProofs.GaussianMultilinear
import PEPSProofs.TorusSmall
import PEPSProofs.BiasConstantLogTail

/-! The all-ones product background in the original basis in the proof of
`bias:thm:constant`. Normalizing by its squared norm removes the distribution
parameters from the algorithm. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L]

/-- The bias parameters occur only in the distribution of the input. -/
def sampleRows (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2) : NativeTorusRows L 2 2 :=
  fun v s i ↦ μ + (σ : ℂ) * nativeTorusGaussianRows x v s i

/-- Unobserved sites have every physical and virtual entry equal to one. -/
def fill (A : NativeTorusRows L 2 2) (U : Finset (TorusVertex L L)) : NativeTorusRows L 2 2 :=
  fun v s i ↦ if v ∈ U then A v s i else 1

def normalized (A : NativeTorusRows L 2 2) (U : Finset (TorusVertex L L)) : ℝ :=
  nativeTorusSquaredNorm (fill A U) / 32 ^ (L * L)

theorem norm_univ (A : NativeTorusRows L 2 2) :
    32 ^ (L * L) * normalized A Finset.univ = nativeTorusSquaredNorm A := by
  have h : fill A Finset.univ = A := by funext v s i; simp [fill]
  rw [normalized, h, mul_div_cancel₀ _ (by positivity)]

theorem normalized_empty (A : NativeTorusRows L 2 2) : normalized A ∅ = 1 := by
  have hc : Fintype.card (TorusVertex L L → Fin 2) = 2 ^ (L * L) := by
    simp [TorusVertex]
  have hf (s : TorusVertex L L → Fin 2) :
      torusBondNetwork (fun v ↦ fill A ∅ v (s v)) 1 1 = ((2 : ℂ) ^ (L * L)) ^ 2 := by
    simp [torusBondNetwork_one, fill, hc, sq]
  rw [normalized, div_eq_iff (by positivity), one_mul, nativeTorusSquaredNorm]
  simp only [hf, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [map_pow, map_pow, ← pow_mul, mul_comm (L * L) 2, pow_mul _ 2 (L * L), ← mul_pow]
  norm_num

private theorem constant_sample (I : Type*) [Fintype I] :
    ∃ d : Sample I, ∀ i, coordinate i d = 1 := by
  let d : Sample I := WithLp.toLp 2 (fun i : I × Fin 2 ↦ if i.2 = 0 then Real.sqrt 2 else 0)
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨d, fun i ↦ ?_⟩
  rw [coordinate_apply]
  norm_num [d, PiLp.toLp_apply, hs]

private theorem filled_amplitude_nonzero (μ : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (U : Finset (TorusVertex L L)) :
    ∀ᵐ x ∂nativeTorusLaw L 2 2,
      torusBondNetwork (fun v ↦ fill (sampleRows μ σ x) U v 0) 1 1 ≠ 0 := by
  let V := TorusVertex L L
  let J := (V → Fin 2) × (V → Fin 2)
  let I := Fin 2 × TorusLegs (Fin 2)
  let idx (q : J) (v : V) : I :=
    (0, q.2 v, q.1 v, q.2 (v.1, v.2 - 1), q.1 (v.1 - 1, v.2))
  obtain ⟨d, hd⟩ := constant_sample I
  have hw : (∑ q : J, ∏ v : V, coordinate (idx q v) d) ≠ 0 := by
    simp only [hd, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs := Complex.ofReal_ne_zero.mpr hσ.ne'
  have h := gaussian_partial_multilinear_nonzero idx d μ σ hs U hw
  change ∀ᵐ x : V → Sample I ∂Measure.pi (fun _ : V ↦ law I), _
  filter_upwards [h] with x hx
  rw [torusBondNetwork_one, ← Fintype.sum_prod_type']
  simp only [hd] at hx
  exact hx

/-- A single probability-one event works for every active set. The
positive noise scale suffices, even for zero mean. -/
theorem normalized_ae_pos (μ : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ x ∂nativeTorusLaw L 2 2, ∀ U, 0 < normalized (sampleRows μ σ x) U := by
  refine ae_all_iff.mpr fun U ↦ ?_
  filter_upwards [filled_amplitude_nonzero μ hσ U] with x hx
  apply div_pos _ (by positivity)
  let s : TorusVertex L L → Fin 2 := fun _ ↦ 0
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hx)
    (Finset.single_le_sum (f := fun τ : TorusVertex L L → Fin 2 ↦
      Complex.normSq (torusBondNetwork (fun v ↦ fill (sampleRows μ σ x) U v (τ v)) 1 1))
      (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ s))

theorem measurable_normalized (μ : ℂ) (σ : ℝ) (U : Finset (TorusVertex L L)) :
    Measurable fun x : nativeTorusSamples L 2 2 ↦ normalized (sampleRows μ σ x) U := by
  unfold normalized nativeTorusSquaredNorm
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun s _ ↦ Complex.continuous_normSq.measurable.comp ?_
  simp only [torusBondNetwork_one]
  refine Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
    Finset.measurable_fun_prod _ fun v _ ↦ ?_
  by_cases hv : v ∈ U
  · simp only [fill, ite_eq_left hv, sampleRows, nativeTorusGaussianRows, coordinate_apply]
    fun_prop
  · simp only [fill, ite_eq_right hv]
    exact measurable_const

/-- Dividing the active sites by the mean gives the normalization in
`bias:eq:meanbackground` before the common orthogonal basis change. -/
def meanBackground (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2)
    (U : Finset (TorusVertex L L)) : ℝ :=
  normalized (sampleRows μ σ x) U / (‖μ‖ ^ 2) ^ U.card

theorem meanBackground_empty (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2) :
    meanBackground μ σ x ∅ = 1 := by
  simp [meanBackground, normalized_empty]

theorem meanBackground_ae_pos {μ : ℂ} {σ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ) :
    ∀ᵐ x ∂nativeTorusLaw L 2 2, ∀ U, 0 < meanBackground μ σ x U := by
  filter_upwards [normalized_ae_pos μ hσ] with x hx U
  exact div_pos (hx U) (by positivity)

theorem meanBackground_crossRatio {μ : ℂ} (hμ : μ ≠ 0) (σ : ℝ)
    (x : nativeTorusSamples L 2 2) (U : Finset (TorusVertex L L)) (v w : TorusVertex L L)
    (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    crossRatio (meanBackground μ σ x) U v w =
      crossRatio (normalized (sampleRows μ σ x)) U v w := by
  have hvi : v ∉ insert w U := by simp [hvw, hv]
  have hn : 0 < ‖μ‖ ^ 2 := by positivity
  simp only [crossRatio, meanBackground, Finset.card_insert_of_notMem hvi,
    Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hw, div_mul_div_comm,
    ← pow_add]
  rw [show U.card + 1 + 1 + U.card = U.card + 1 + (U.card + 1) by omega]
  exact div_div_div_cancel_right₀ (by positivity) _ _

theorem measurable_meanBackground (μ : ℂ) (σ : ℝ) (U : Finset (TorusVertex L L)) :
    Measurable fun x : nativeTorusSamples L 2 2 ↦ meanBackground μ σ x U :=
  (measurable_normalized μ σ U).div_const _

end PEPSProofs.BiasConstant
