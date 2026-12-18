import PEPSProofs.CheckerboardMixedSpectator
import PEPSProofs.CheckerboardCurveSite

/-! Scalar terms of fd:eq:checker6AB. Center each of the p physical blocks at
the common full-sample average. Exchangeability recovers each block's second moment. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn


open CheckerboardStar

variable {I : Type*} [Fintype I] {k : ℕ}

theorem cbMixed_inverse_le {j : ℕ} (hk : 2 < k) (hkj : k ≤ j) :
    (inverseSecond j : ℝ) ≤ inverseSecond k := by
  have e (n : ℕ) (hn : 2 < n) : inverseSecond n = FrontierFive.inverseSecond (n : ℚ) := by
    rw [inverseSecond, FrontierFive.inverseSecond, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_one, Nat.cast_ofNat]
  rw [e k hk, e j (hk.trans_le hkj)]
  exact_mod_cast LargeBondFrontier.inverseSecond_le (show (2 : ℚ) < k by exact_mod_cast hk)
    (show (k : ℚ) ≤ j by exact_mod_cast hkj)

theorem cbMixed_moment_le {j : ℕ} (hk : 2 < k) (hkj : k ≤ j) :
    cbMixedScalarMoment j ≤ cbMixedScalarMoment k := by
  have h : 0 < (k : ℝ) := by positivity
  exact mul_le_mul (cbMixed_inverse_le hk hkj)
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) h (by exact_mod_cast hkj)))
    (by positivity) (by unfold inverseSecond; positivity)

theorem cbMixed_price_eq (hk : 2 < k) :
    cbMixedScalarMoment k / k = ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  have ha : (2 : ℝ) < k := by exact_mod_cast hk
  have hn : (k : ℝ) ≠ 0 := by positivity
  rw [cbMixedScalarMoment, inverseSecond, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_natCast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_one, Nat.cast_ofNat]
  field_simp

theorem cbMixed_real_sq (z : ℂ) (r : ℝ) :
    z.re ^ 2 / r ^ 2 ≤ Complex.normSq (z / (r : ℂ)) := by
  rw [map_div₀, Complex.normSq_ofReal, sq, sq]
  exact div_le_div_of_nonneg_right (Complex.re_sq_le_normSq z) (mul_self_nonneg _)

theorem cbMixed_real_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} {f : Ω → ℝ} {C : ℝ} (hu : Measurable u) (hn : ∀ z, 0 ≤ u z)
    (he : ∀ z, u z ≤ f z) (hf : Integrable f μ ∧ (∫ z, f z ∂μ) ≤ C) :
    Integrable u μ ∧ (∫ z, u z ∂μ) ≤ C := by
  have hi := hf.1.mono_nonneg hu.aestronglyMeasurable (ae_of_all _ hn) (ae_of_all _ he)
  exact ⟨hi, (integral_mono hi hf.1 he).trans hf.2⟩

theorem cbMixed_scalar_same [DecidableEq I] (hk : 2 < k)
    {B T : Matrix I I ℂ} (hb : B.trace = 0) (hT : T.PosSemidef) (ht : T.trace = 1) :
    let f := fun g ↦ gaussianProbeTrace B g ^ 2 / gaussianProbeTrace T g ^ 2
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      cbMixedScalarMoment k / k * ‖B‖ ^ 2 := by
  intro f
  have hi := (deletion_scalar_density_bound hk B T hb hT ht).2
  have hsize : (∑ j : I × I, Complex.normSq (B j.2 j.1)) = ‖B‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
    rw [sum_comm]
  rw [hsize, ← cbMixed_price_eq hk] at hi
  exact cbMixed_real_bound (((measurable_gaussianProbeTrace B).pow_const 2).div
      ((measurable_gaussianProbeTrace T).pow_const 2))
    (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun g ↦ cbMixed_real_sq (B * gaussianProbeMatrix g).trace _) hi

/-- The centered probe p Πₛ − I on the merged rows. -/
def cbMixedSign {p : ℕ} (k : ℕ) (s : Fin p) : Matrix (Fin (p * k)) (Fin (p * k)) ℂ :=
  Matrix.diagonal fun i ↦
    (if (finProdFinEquiv.symm i : Fin p × Fin k).1 = s then (p : ℂ) else 0) - 1

theorem cbMixed_sign_trace {p : ℕ} (k : ℕ) (s : Fin p) : (cbMixedSign k s).trace = 0 := by
  rw [cbMixedSign, Matrix.trace_diagonal, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [sum_sub_distrib, mul_comm]

theorem cbMixed_sign_size {p : ℕ} (k : ℕ) (s : Fin p) :
    (∑ j : Fin (p * k) × Fin (p * k), Complex.normSq (cbMixedSign k s j.2 j.1)) =
      ((p * k : ℕ) : ℝ) * (p - 1 : ℝ) := by
  have he (a : Fin p) :
      Complex.normSq ((if a = s then (p : ℂ) else 0) - 1) =
        (if a = s then (p : ℝ) ^ 2 - 2 * p else 0) + 1 := by
    split
    · simp [Complex.normSq_apply]
      ring
    · simp
  have hd (u : Fin (p * k) → ℂ) :
      (∑ j : Fin (p * k) × Fin (p * k), Complex.normSq (Matrix.diagonal u j.2 j.1)) =
        ∑ i, Complex.normSq (u i) := by
    simp [Fintype.sum_prod_type, Matrix.diagonal_apply, apply_ite Complex.normSq]
  rw [cbMixedSign, hd]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [he, sum_add_distrib]
  ring

def cbMixedMerge (k : ℕ) (I : Type*) (p : ℕ) : Fin p × (Fin k × I) ≃ Fin (p * k) × I :=
  (Equiv.prodAssoc (Fin p) (Fin k) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))

theorem cbMixed_block_entry {p : ℕ} (B : Matrix I I ℂ) (g : Sample (Fin p × (Fin k × I)))
    (s : Fin p) (i t : Fin k) :
    deletionRowOutput B (reindexSample (cbMixedMerge k I p) g)
      (finProdFinEquiv (s, i)) (finProdFinEquiv (s, t)) =
      (p : ℂ)⁻¹ * deletionRowOutput B (closedRowBlock s g) i t := by
  have he (i : Fin k) (j : I) : (cbMixedMerge k I p).symm (finProdFinEquiv (s, i), j) = (s, i, j) := by
    simp [cbMixedMerge]
  simp only [deletionRowOutput, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    deletionGaussianRows, coordinate_reindexSample, he, coordinate_closedRowBlock, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_mul, Complex.ofReal_mul, mul_inv]
  ring

theorem cbMixed_sign_difference {p : ℕ} (s : Fin p) (B : Matrix I I ℂ)
    (g : Sample (Fin p × (Fin k × I))) :
    (deletionRowOutput Bᵀ (reindexSample (cbMixedMerge k I p) g) * cbMixedSign k s).trace.re =
      gaussianProbeTrace B (closedRowBlock s g) - closedTracedProbe B g := by
  let M := deletionRowOutput Bᵀ (reindexSample (cbMixedMerge k I p) g)
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.neZero s).out
  have he : (M * cbMixedSign k s).trace =
      (deletionRowOutput Bᵀ (closedRowBlock s g)).trace - M.trace := by
    rw [cbMixedSign, Matrix.trace, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, mul_sub, mul_one, sum_sub_distrib]
    congr 1
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, mul_ite, mul_zero, ← ite_sum_zero]
    simp [M, cbMixed_block_entry, mul_comm, hp]
  rw [he, Complex.sub_re, cbCurve_probe]
  unfold M
  rw [cbCurve_probe, Matrix.transpose_transpose]
  rfl

theorem cbMixed_difference_bound [DecidableEq I] {p : ℕ} (s : Fin p) (hk : 2 < k)
    (B : Matrix I I ℂ) {T : Matrix I I ℂ} (hT : T.PosSemidef) (ht : T.trace = 1) :
    let μ := law (Fin p × (Fin k × I))
    let f := fun g ↦ (gaussianProbeTrace B (closedRowBlock s g) -
      closedTracedProbe B g) ^ 2 / closedTracedProbe T g ^ 2
    Integrable f μ ∧ (∫ g, f g ∂μ) ≤
      (p - 1 : ℝ) * (cbMixedScalarMoment (p * k) / (p * k : ℕ) * ‖B‖ ^ 2) := by
  intro μ f
  have hn : 2 < p * k := hk.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Fin.neZero s).out))
  have hd := deletion_row_density_integral hn (cbMixedSign k s) (cbMixed_sign_trace k s)
    Bᵀ Tᵀ hT.transpose ((Matrix.trace_transpose _).trans ht)
  dsimp only at hd
  rw [Matrix.transpose_transpose, cbMixed_sign_size] at hd
  have hr := reindexSample_measurePreserving (cbMixedMerge k I p)
  have hp := cbCurve_pull_mean hr
    (f := fun g ↦ Complex.normSq ((deletionRowOutput Bᵀ g * cbMixedSign k s).trace /
      (gaussianProbeTrace T g : ℂ))) hd
  have hm (i : Fin p) : Measurable (fun g : Sample (Fin p × (Fin k × I)) ↦
      gaussianProbeTrace B (closedRowBlock i g)) :=
    (measurable_gaussianProbeTrace B).comp (closedRowBlock_measurePreserving i).measurable
  have ht' : Measurable (closedTracedProbe (d := k) (p := p) T) :=
    (measurable_gaussianProbeTrace T).comp hr.measurable
  have hb' : Measurable (closedTracedProbe (d := k) (p := p) B) :=
    (measurable_gaussianProbeTrace B).comp hr.measurable
  have hu : Measurable f := (((hm s).sub hb').pow_const 2).div (ht'.pow_const 2)
  have he := cbMixed_real_bound hu (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun g ↦ by unfold f; rw [← cbMixed_sign_difference s]; exact cbMixed_real_sq _ _) hp
  refine ⟨he.1, he.2.trans ?_⟩
  rw [cbMixed_price_eq hn, div_mul_eq_mul_div]
  have hsize : (∑ j : I × I, Complex.normSq (Bᵀ j.1 j.2)) = ‖B‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum,
      Matrix.transpose_apply]
    rw [sum_comm]
  rw [hsize]
  have hh : (2 : ℝ) < ↑(p * k : ℕ) := by exact_mod_cast hn
  have hpos : 0 ≤ (p - 1 : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast Nat.pos_of_ne_zero (Fin.neZero s).out)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by nlinarith only [mul_nonneg hpos (sq_nonneg ‖B‖)])
    (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr hh.le))

theorem cbMixed_block_swap {p : ℕ} (s t : Fin p) (B T : Matrix I I ℂ) :
    let μ := law (Fin p × (Fin k × I))
    let f := fun i g ↦ gaussianProbeTrace B (closedRowBlock i g) ^ 2 / closedTracedProbe T g ^ 2
    Integrable (f s) μ → (∫ g, f t g ∂μ) = ∫ g, f s g ∂μ := by
  intro μ f hi
  let e := (Equiv.swap s t).prodCongr (Equiv.refl (Fin k × I))
  let R := reindexSample e
  have hr : MeasurePreserving R μ μ := reindexSample_measurePreserving e
  have he (A : Matrix I I ℂ) (i : Fin p) (g : Sample (Fin p × (Fin k × I))) :
      gaussianProbeTrace A (closedRowBlock i (R g)) =
        gaussianProbeTrace A (closedRowBlock (Equiv.swap s t i) g) := by
    unfold gaussianProbeTrace
    congr 3
  have hf : f t = fun g ↦ f s (R g) := by
    funext g
    have hd : closedTracedProbe T (R g) = closedTracedProbe T g := by
      simp only [closedTracedProbe_eq_closedWeightedProbe, closedWeightedProbe, he]
      exact Equiv.sum_comp (Equiv.swap s t) (fun u ↦
        (p : ℝ)⁻¹ * gaussianProbeTrace T (closedRowBlock u g))
    unfold f
    rw [hd, he, Equiv.swap_apply_left]
  rw [hf, ← integral_map hr.measurable.aemeasurable
    (show Integrable (f s) (μ.map R) by rw [hr.map_eq]; exact hi).aestronglyMeasurable, hr.map_eq]

theorem cbMixed_variance {p : ℕ} (X : Fin p → ℝ) (A Z : ℝ) (h : ∑ s, X s = p * A) :
    (∑ s, X s ^ 2 / Z ^ 2) =
      (p : ℝ) * (A ^ 2 / Z ^ 2) + ∑ s, (X s - A) ^ 2 / Z ^ 2 := by
  rw [← sum_div, ← sum_div, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem cbMixed_variance_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    {f b : Fin p → Ω → ℝ} {a : Ω → ℝ} {C : ℝ} (i : Fin p)
    (ha : Integrable a μ ∧ (∫ g, a g ∂μ) ≤ C)
    (hb : ∀ s, Integrable (b s) μ ∧ (∫ g, b s g ∂μ) ≤ (p - 1 : ℝ) * C)
    (hm : ∀ s, Measurable (f s)) (hn : ∀ s g, 0 ≤ f s g)
    (he : (fun g ↦ ∑ s, f s g) = fun g ↦ (p : ℝ) * a g + ∑ s, b s g)
    (hswap : ∀ s, Integrable (f i) μ → (∫ g, f s g ∂μ) = ∫ g, f i g ∂μ) :
    Integrable (f i) μ ∧ (∫ g, f i g ∂μ) ≤ (p : ℝ) * C := by
  have hd : Integrable (fun g ↦ ∑ s, b s g) μ :=
    integrable_finsetSum _ fun s _ ↦ (hb s).1
  have hi : Integrable (fun g ↦ ∑ s, f s g) μ := by
    rw [he]
    exact (ha.1.const_mul _).add hd
  have hf (s : Fin p) : Integrable (f s) μ :=
    hi.mono_nonneg (hm s).aestronglyMeasurable (ae_of_all _ (hn s)) (ae_of_all _ fun g ↦
      single_le_sum (f := fun j ↦ f j g) (fun j _ ↦ hn j g) (mem_univ s))
  refine ⟨hf i, ?_⟩
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.neZero i).out
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ s : Fin p, ∫ g, f s g ∂μ := by simp [fun s ↦ hswap s (hf i)]
    _ = (p : ℝ) * (∫ g, a g ∂μ) + ∑ s, ∫ g, b s g ∂μ := by
      rw [← integral_finsetSum _ (fun s _ ↦ hf s), he, integral_add (ha.1.const_mul _) hd,
        integral_const_mul, integral_finsetSum _ (fun s _ ↦ (hb s).1)]
    _ ≤ (p : ℝ) * C + ∑ _s : Fin p, (p - 1 : ℝ) * C :=
      add_le_add (mul_le_mul_of_nonneg_left ha.2 hp.le) (sum_le_sum fun s _ ↦ (hb s).2)
    _ = _ := by simp; ring

theorem cbMixed_scalar_blocks {p : ℕ} [DecidableEq I] (hk : 2 < k) (i : Fin p)
    {B T : Matrix I I ℂ} (hb : B.trace = 0) (hT : T.PosSemidef) (ht : T.trace = 1) :
    let μ := law (Fin p × (Fin k × I))
    let f := fun s g ↦ gaussianProbeTrace B (closedRowBlock s g) ^ 2 / closedTracedProbe T g ^ 2
    Integrable (f i) μ ∧ (∫ g, f i g ∂μ) ≤ cbMixedScalarMoment (p * k) / k * ‖B‖ ^ 2 := by
  intro μ f
  let a := fun g ↦ closedTracedProbe (p := p) (d := k) B g ^ 2 / closedTracedProbe T g ^ 2
  let b := fun s (g : Sample (Fin p × (Fin k × I))) ↦
    (gaussianProbeTrace B (closedRowBlock s g) - closedTracedProbe B g) ^ 2 / closedTracedProbe T g ^ 2
  let C := cbMixedScalarMoment (p * k) / (p * k : ℕ) * ‖B‖ ^ 2
  have hr := reindexSample_measurePreserving (cbMixedMerge k I p)
  have hn : 2 < p * k := hk.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Fin.neZero i).out))
  have ha : Integrable a μ ∧ (∫ g, a g ∂μ) ≤ C :=
    cbCurve_pull_mean hr (f := fun g ↦ gaussianProbeTrace B g ^ 2 / gaussianProbeTrace T g ^ 2)
      (cbMixed_scalar_same hn hb hT ht)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.neZero i).out
  have hc : cbMixedScalarMoment (p * k) / k * ‖B‖ ^ 2 = (p : ℝ) * C := by
    simp only [C, Nat.cast_mul]
    field_simp
  rw [hc]
  refine cbMixed_variance_mean (f := f) (b := b) i ha
    (fun s ↦ cbMixed_difference_bound s hk B hT ht) ?_
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    (fun s ↦ cbMixed_block_swap i s B T)
  · intro s
    exact (((measurable_gaussianProbeTrace B).comp (closedRowBlock_measurePreserving s).measurable).pow_const 2).div
      (((measurable_gaussianProbeTrace T).comp hr.measurable).pow_const 2)
  funext g
  apply cbMixed_variance (fun s ↦ gaussianProbeTrace B (closedRowBlock s g))
    (closedTracedProbe B g) (closedTracedProbe T g)
  rw [closedTracedProbe_eq_closedWeightedProbe, closedWeightedProbe, ← mul_sum, mul_inv_cancel_left₀ hp]

end PEPSProofs.ReadoutBorn
