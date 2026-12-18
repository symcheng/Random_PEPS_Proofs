import PEPSProofs.CheckerboardWardHigherRotation
import PEPSProofs.CheckerboardWardPurity

/-! The factor in fd:eq:checker6hardblack for p ≥ 3. Both marginal
densities and the common signal are rotated by the same white unitaries. -/

open Matrix Finset MeasureTheory TopologicalSpace
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn
namespace HigherWard

variable {L I : Type*} [Fintype L] [DecidableEq L] [Fintype I] {p : ℕ}
  (J : Finset L) (S T : Op L p) (M : I → Op L p) (w : ℝ)

def weight (U : Rotations L p) := w * ∑ i, cbWardWhiteError J (M i) U

def reduced (U : Rotations L p) := cbWardReduced (cbWardSpin U S)

theorem weight_integrable : Integrable (weight J M w) (cbWardHaar L (White p)) := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun i _ ↦ cbWard_white_error_integrable J (M i)

theorem weight_nonneg (hw : 0 ≤ w) (U : Rotations L p) : 0 ≤ weight J M w U := by
  refine mul_nonneg hw (sum_nonneg fun i _ ↦ ?_)
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem measurable_reduced : Measurable (reduced S) := by
  let _ : MetrizableSpace (Matrix (White p) (White p) ℂ) :=
    inferInstanceAs (MetrizableSpace (White p → White p → ℂ))
  let _ : MetrizableSpace (unitaryGroup (White p) ℂ) :=
    MetrizableSpace.subtype (unitaryGroup (White p) ℂ : Set (Matrix (White p) (White p) ℂ))
  apply Measurable.of_eval_matrix
  intro i j
  simp only [reduced, cbWardReduced, partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun _ _ ↦
    ((cbWard_continuous_spin S).matrix_elem _ _).measurable

def factor (keep : Bool) (s : Fin p) (θ : ℝ) (U : Rotations L p) :=
  cbWardFactor (cbWardCorrection keep) (cbWardBlockPurity s (reduced S U) (reduced T U) θ)

/-- The same integrated polynomial as for qubits works pointwise in
the mixing parameter. The active row can be any of the p physical rows. -/
theorem angle_bound (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (hs : S.PosSemidef) (hs₁ : S.trace = 1) (ht : T.PosSemidef) (ht₁ : T.trace = 1)
    (hm : ∀ i, (M i).IsHermitian) (hw : 0 ≤ w)
    (keep : Bool) (s : Fin p) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let μ := cbWardHaar L (White p)
    let X := weight J M w
    Integrable (fun U ↦ factor S T keep s θ U * X U) μ ∧
    (∫ U, factor S T keep s θ U * X U ∂μ) ≤ cbWardAverage keep θ * ∫ U, X U ∂μ := by
  intro μ X
  have hi := weight_integrable J M w
  have hn := weight_nonneg J M w hw
  have ha := measurable_reduced S
  have hb := measurable_reduced T
  obtain ⟨hf, he⟩ := cbWard_factor_compare μ keep hθ hi hn
    (measurable_cbWardNorm ha) (measurable_cbWardNorm hb) (measurable_cbWardBlockPurity s ha hb θ)
    (ae_of_all _ (purity_range S hs hs₁)) (ae_of_all _ (purity_range T ht ht₁))
    (fun U ↦ cbWard_purity_rows (by omega) s (reduced S U) (reduced T U) hθ)
  have hS := summed_rotation J S hp hL hs hs₁ M hm hw
  have hT := summed_rotation J T hp hL ht ht₁ M hm hw
  exact ⟨hf, he.trans (cbWard_envelope_rates keep cbWard_higher_rates hθ (integral_nonneg hn)
    hS.1 hT.1 hS.2 hT.2)⟩

theorem continuous_reduced : Continuous (reduced S) := by
  apply continuous_matrix
  intro i j
  simp only [reduced, cbWardReduced, partialTraceRight_apply, Matrix.submatrix_apply]
  exact continuous_finsetSum _ fun _ _ ↦ (cbWard_continuous_spin S).matrix_elem _ _

theorem continuous_block (s : Fin p) :
    Continuous (fun z : ℝ × Rotations L p ↦
      cbWardBlockPurity s (reduced S z.2) (reduced T z.2) z.1) := by
  unfold cbWardBlockPurity
  apply Continuous.div_const
  refine continuous_finsetSum _ fun u _ ↦ Continuous.pow (Continuous.norm ?_) _
  have hs := (continuous_reduced S).comp (continuous_snd (X := ℝ))
  have ht := (continuous_reduced T).comp (continuous_snd (X := ℝ))
  by_cases hu : u = s
  · simp only [checkerboardRootRayBlocks, ite_eq_left hu, zero_smul, add_zero]
    exact (((continuous_const.sub continuous_fst).mul continuous_const).smul ht).add
      (continuous_fst.smul hs)
  · simp only [checkerboardRootRayBlocks, ite_eq_right hu, add_zero]
    exact ((continuous_const.sub continuous_fst).mul continuous_const).smul ht

theorem block_range (hp : 3 ≤ p) (hs : S.PosSemidef) (hs₁ : S.trace = 1)
    (ht : T.PosSemidef) (ht₁ : T.trace = 1) (s : Fin p)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (U : Rotations L p) :
    cbWardBlockPurity s (reduced S U) (reduced T U) θ ∈ Set.Icc (0 : ℝ) (1 / 6) := by
  obtain ⟨h₀, hb⟩ := cbWard_purity_rows (by omega) s (reduced S U) (reduced T U) hθ
  obtain ⟨hl, hr, he⟩ := cbWard_weights hθ
  refine ⟨h₀, hb.trans ?_⟩
  refine (add_le_add (mul_le_of_le_one_right hl (purity_range S hs hs₁ U).2)
    (mul_le_of_le_one_right hr (purity_range T ht ht₁ U).2)).trans ?_
  rw [he]
  exact (cbWard_zeta_range hθ).2

theorem factor_continuous (hp : 3 ≤ p) (hs : S.PosSemidef) (hs₁ : S.trace = 1)
    (ht : T.PosSemidef) (ht₁ : T.trace = 1) (keep : Bool) (s : Fin p) :
    ContinuousOn (Function.uncurry (factor S T keep s))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hf : ContinuousOn (cbWardFactor (cbWardCorrection keep)) (Set.Icc (0 : ℝ) (1 / 6)) := by
    unfold cbWardFactor
    refine ContinuousOn.div (continuousOn_const.add (ContinuousOn.div
      (continuousOn_const.mul continuousOn_id) (continuousOn_const.add continuousOn_id) ?_))
      ((continuousOn_const.sub continuousOn_id).mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))) ?_
    · intro x hx
      change 1 + x ≠ 0
      linarith [hx.1]
    · intro x hx
      change (1 - x) * (1 - 2 * x) ≠ 0
      exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.2])
  exact hf.comp (continuous_block S T s).continuousOn
    (fun z hz ↦ block_range S T hp hs hs₁ ht ht₁ s hz.1 z.2)

/-- Integrate the white-site estimate over the whole mixing interval.
There is no integrability or moment premise on the conclusion's integrand. -/
theorem integrated_price (hp : 3 ≤ p) (hL : Fintype.card L = 3)
    (hs : S.PosSemidef) (hs₁ : S.trace = 1) (ht : T.PosSemidef) (ht₁ : T.trace = 1)
    (hm : ∀ i, (M i).IsHermitian) (hw : 0 ≤ w) (keep : Bool) (s : Fin p) :
    let μ := cbWardHaar L (White p)
    let X := weight J M w
    let F := fun θ ↦ cbWardRow keep * ∫ U, factor S T keep s θ U * X U ∂μ
    IntervalIntegrable F volume 0 1 ∧
      (∫ θ in (0 : ℝ)..1, F θ) ≤ cbWardPrice keep * ∫ U, X U ∂μ := by
  intro μ X F
  let _ : MetrizableSpace (Matrix (White p) (White p) ℂ) :=
    inferInstanceAs (MetrizableSpace (White p → White p → ℂ))
  let _ : MetrizableSpace (unitaryGroup (White p) ℂ) :=
    MetrizableSpace.subtype (unitaryGroup (White p) ℂ : Set (Matrix (White p) (White p) ℂ))
  have hc : Continuous X :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ cbWard_continuous_error J (M i))
  have hf : ContinuousOn F (Set.Icc 0 1) := by
    apply continuousOn_const.mul
    apply continuousOn_integral_of_compact_support (f := fun θ U ↦ factor S T keep s θ U * X U)
      isCompact_univ
    · exact (factor_continuous S T hp hs hs₁ ht ht₁ keep s).mul (hc.comp continuous_snd).continuousOn
    · exact fun _ _ _ hn ↦ (hn trivial).elim
  have hi : IntervalIntegrable F volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  refine ⟨hi, cbWard_integrate keep hi ?_⟩
  intro θ hθ
  have hr : 0 ≤ cbWardRow keep := by cases keep <;> norm_num [cbWardRow]
  exact mul_le_mul_of_nonneg_left
    (angle_bound J S T M w hp hL hs hs₁ ht ht₁ hm hw keep s hθ).2 hr

end HigherWard

end PEPSProofs.ReadoutBorn
