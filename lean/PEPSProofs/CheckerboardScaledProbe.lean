import PEPSProofs.CheckerboardMixedMatrix
import PEPSProofs.CheckerboardScaledRows

/-! The two Gaussian denominators in fd:eq:checker6AB come from a single
root tensor. Integrate their geometric mean on that same sample space
before weakening either row count. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open CheckerboardStar (inverseSecond)
open FrontierTracelessBasis (Direction numberedObservable)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sqrt_memLp {f : Ω → ℝ} (hi : Integrable f μ) (hf : ∀ u, 0 ≤ f u) :
    MemLp (fun u ↦ Real.sqrt (f u)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Real.sq_sqrt (hf _)] using hi

/-- This estimate also holds on the zero sets of either denominator. -/
theorem pair_mean (N a b : Ω → ℝ) (hn : ∀ u, 0 ≤ N u) {A B C : ℝ} (hc : 0 ≤ C)
    (ha : Integrable (fun u ↦ N u / a u ^ 2) μ ∧ (∫ u, N u / a u ^ 2 ∂μ) ≤ A * C)
    (hb : Integrable (fun u ↦ N u / b u ^ 2) μ ∧ (∫ u, N u / b u ^ 2 ∂μ) ≤ B * C) :
    Integrable (fun u ↦ N u / |a u * b u|) μ ∧
      (∫ u, N u / |a u * b u| ∂μ) ≤ Real.sqrt (A * B) * C := by
  let X u := N u / a u ^ 2
  let Y u := N u / b u ^ 2
  have hx (u) : 0 ≤ X u := div_nonneg (hn u) (sq_nonneg _)
  have hy (u) : 0 ≤ Y u := div_nonneg (hn u) (sq_nonneg _)
  have hX := sqrt_memLp ha.1 hx
  have hY := sqrt_memLp hb.1 hy
  have he (u) : N u / |a u * b u| = Real.sqrt (X u) * Real.sqrt (Y u) := by
    rw [← Real.sqrt_mul (hx u), show X u * Y u = (N u / |a u * b u|) ^ 2 by
      unfold X Y
      rw [div_pow, sq_abs, mul_pow, sq (N u), div_mul_div_comm]]
    exact (Real.sqrt_sq (div_nonneg (hn u) (abs_nonneg _))).symm
  simp_rw [he]
  refine ⟨hX.integrable_mul hY, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun u ↦ Real.sqrt (X u)) (g := fun u ↦ Real.sqrt (Y u)) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hX) (by simpa only [ENNReal.ofReal_ofNat] using hY)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (hx _), Real.sq_sqrt (hy _)] at h
  refine h.trans ?_
  rw [← Real.sqrt_mul (integral_nonneg hx)]
  refine (Real.sqrt_le_sqrt (mul_le_mul ha.2 hb.2 (integral_nonneg hy)
    ((integral_nonneg hx).trans ha.2))).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq C, Real.sqrt_mul' _ (sq_nonneg C), Real.sqrt_sq hc]

variable {I S : Type*} [Fintype I] [Fintype S] {D o a k j : ℕ}

/-- Sum the selected-leg directions for a bath of size a, without
replacing a by its minimum at an unmeasured site. -/
def probeSum (D o a : ℕ) (B : S → Matrix I I ℂ) (g : Sample (Fin (a * D ^ o) × I)) : ℝ :=
  ∑ q : (Fin o → Direction D) × S, Complex.normSq
    (deletionRowOutput (B q.2) g * FrontierHaar.bathLift a (numberedObservable q.1)).trace

theorem probe_nonneg (B : S → Matrix I I ℂ) (g : Sample (Fin (a * D ^ o) × I)) :
    0 ≤ probeSum D o a B g := by
  exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

def probeFactor (D o a : ℕ) : ℝ :=
  ((D ^ 2 - 1 : ℕ) : ℝ) ^ o * ((a : ℝ) / ((a * D ^ o : ℕ) : ℝ) ^ 2)

theorem probe_mean [NeZero D] (ho : 0 < o) (B : S → Matrix I I ℂ)
    {g : Ω → Sample (Fin (a * D ^ o) × I)} {d : Ω → ℝ}
    (h : CbMixedRowBound μ g d j) :
    Integrable (fun u ↦ probeSum D o a B (g u) / d u ^ 2) μ ∧
    (∫ u, probeSum D o a B (g u) / d u ^ 2 ∂μ) ≤
      (inverseSecond j : ℝ) * (probeFactor D o a * ∑ i, ‖B i‖ ^ 2) := by
  let M (q : (Fin o → Direction D) × S) := FrontierHaar.bathLift a (numberedObservable q.1)
  have hm (q) : (M q).trace = 0 := by
    unfold M
    rw [FrontierHaar.bathLift_trace, FrontierTracelessBasis.numberedObservable_trace ho, mul_zero]
  have hf (q) := h (M q) (hm q) (B q.2)
  have he (u) : probeSum D o a B (g u) / d u ^ 2 =
      ∑ q, cbMixedRowScore (M q) (B q.2) (g u) (d u) := by
    simp only [probeSum, M, cbMixedRowScore, map_div₀, Complex.normSq_ofReal, ← sum_div, pow_two]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun q _ ↦ (hf q).1), ?_⟩
  rw [integral_finsetSum _ (fun q _ ↦ (hf q).1)]
  refine (sum_le_sum fun q _ ↦ (hf q).2).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [M, FrontierHaar.bathLift_frobenius_sq,
    FrontierTracelessBasis.numberedObservable_frobenius_sq, mul_one, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, FrontierTracelessBasis.card_product_directions, probeFactor]
  push_cast
  ring

theorem probe_price [NeZero D] (hk : 2 < a * D ^ o) :
    probeFactor D o a =
      ((rowFactor D o (a * D ^ o) * (1 - 1 / ((a * D ^ o : ℕ) : ℚ) ^ 2) : ℚ) : ℝ) := by
  have h : (2 : ℝ) < ((a * D ^ o : ℕ) : ℝ) := by exact_mod_cast hk
  have hs : 0 < ((a * D ^ o : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  have ha : 0 < a := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hk
  have hd : 0 < D := NeZero.pos D
  unfold probeFactor rowFactor
  push_cast at hs ⊢
  have cancel {r : ℝ} (s : ℝ) (hr : 0 < r ^ 2 - 1) :
      s / (r ^ 2 - 1) * (1 - 1 / r ^ 2) = s / r ^ 2 := by
    have hne : r ^ 2 ≠ 0 := by linarith
    rw [show 1 - 1 / r ^ 2 = (r ^ 2 - 1) / r ^ 2 by rw [sub_div, div_self hne]]
    exact div_mul_div_cancel₀ hr.ne'
  rw [cancel _ hs]
  field_simp

theorem matrix_pair [NeZero D] (ho : 0 < o) (hk : 2 < a * D ^ o) (B : S → Matrix I I ℂ)
    {g : Ω → Sample (Fin (a * D ^ o) × I)} {r s : Ω → ℝ}
    (hr : CbMixedRowBound μ g r (a * D ^ o)) (hs : CbMixedRowBound μ g s j) :
    Integrable (fun u ↦ probeSum D o a B (g u) / |r u * s u|) μ ∧
    (∫ u, probeSum D o a B (g u) / |r u * s u| ∂μ) ≤
      bornMatrix D o (a * D ^ o) j * ∑ i, ‖B i‖ ^ 2 := by
  have hn : 0 ≤ probeFactor D o a := by unfold probeFactor; positivity
  obtain ⟨hi, hb⟩ := pair_mean _ r s (fun u ↦ probe_nonneg B (g u))
    (mul_nonneg hn (sum_nonneg fun _ _ ↦ sq_nonneg _)) (probe_mean ho B hr) (probe_mean ho B hs)
  refine ⟨hi, hb.trans_eq ?_⟩
  rw [probe_price hk, bornMatrix, Rat.cast_mul (inverseSecond _), mul_left_comm, mul_assoc]

/-- Both single-denominator inequalities. The numerator always uses k
retained rows even if the denominator uses all j physical rows. -/
structure ProbeBounds (μ : Measure Ω) (g : Ω → Sample (Fin k × I)) (r : Ω → ℝ) (j : ℕ) :
    Prop where
  matrix : CbMixedRowBound μ g r j
  scalar : ∀ B : Matrix I I ℂ, B.trace = 0 →
    let f := fun u ↦ gaussianProbeTrace B (g u) ^ 2 / r u ^ 2
    Integrable f μ ∧ (∫ u, f u ∂μ) ≤ cbMixedScalarMoment j / k * ‖B‖ ^ 2

theorem full_probe [DecidableEq I] (hk : 2 < k)
    {g : Ω → Sample (Fin k × I)} (hg : MeasurePreserving g μ (law _))
    {T : Matrix I I ℂ} (hT : T.PosSemidef) (ht : T.trace = 1) :
    ProbeBounds μ g (fun u ↦ gaussianProbeTrace T (g u)) k := by
  refine ⟨cbMixed_row_preserve hk hg hT ht, ?_⟩
  intro B hb
  exact cbCurve_pull_mean hg (f := fun z ↦ gaussianProbeTrace B z ^ 2 / gaussianProbeTrace T z ^ 2)
    (cbMixed_scalar_same hk hb hT ht)

theorem block_probe [DecidableEq I] {p : ℕ} (i : Fin p) (hk : 2 < k)
    {g : Ω → Sample (Fin p × (Fin k × I))} (hg : MeasurePreserving g μ (law _))
    {T : Matrix I I ℂ} (hT : T.PosSemidef) (ht : T.trace = 1) :
    ProbeBounds μ (fun u ↦ closedRowBlock i (g u))
      (fun u ↦ closedTracedProbe T (g u)) (p * k) := by
  constructor
  · intro M hM B
    exact cbCurve_pull_mean hg (f := fun z ↦ cbMixedRowScore M B (closedRowBlock i z)
      (closedTracedProbe T z)) (cbMixed_row_blocks hk i hM B hT ht)
  intro B hb
  exact cbCurve_pull_mean hg (f := fun z ↦
    gaussianProbeTrace B (closedRowBlock i z) ^ 2 / closedTracedProbe T z ^ 2)
    (cbMixed_scalar_blocks hk i hb hT ht)

theorem scalar_pair (B : Matrix I I ℂ) (hb : B.trace = 0)
    {g : Ω → Sample (Fin k × I)} {r s : Ω → ℝ}
    (hr : ProbeBounds μ g r k) (hs : ProbeBounds μ g s j) :
    let f := fun u ↦ gaussianProbeTrace B (g u) ^ 2 / |r u * s u|
    Integrable f μ ∧ (∫ u, f u ∂μ) ≤
      Real.sqrt (cbMixedScalarMoment k * cbMixedScalarMoment j) / k * ‖B‖ ^ 2 := by
  intro f
  have hn : 0 ≤ ‖B‖ ^ 2 / (k : ℝ) := by positivity
  have twist (x : ℝ) : x / k * ‖B‖ ^ 2 = x * (‖B‖ ^ 2 / k) := by ring
  rw [twist]
  refine pair_mean _ _ _ (fun u ↦ sq_nonneg _) hn ?_ ?_
  · rw [← twist]
    exact hr.scalar B hb
  rw [← twist]
  exact hs.scalar B hb

theorem scalar_price (D o k j : ℕ) :
    (rowFactor D o k : ℝ) *
        (Real.sqrt (cbMixedScalarMoment k * cbMixedScalarMoment j) / k) =
      bornScalar D o k j := by
  unfold bornScalar cbMixedScalarMoment
  push_cast
  rw [mul_mul_mul_comm (inverseSecond k : ℝ), mul_assoc (inverseSecond k * inverseSecond j : ℝ)]
  ring

open FrontierFive (Cut)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : ℕ}

abbrev InputsAt (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D

abbrev RowsAt (c : Cut G) (x : V) (D : ℕ) := D ^ (c.profile x).2 * D ^ (c.profile x).1

abbrev ChildState (c : Cut G) (x : V) (D : ℕ) :=
  Matrix ((c.fullDeletion x).BoundaryEdge → Fin D) ((c.fullDeletion x).BoundaryEdge → Fin D) ℂ

/-- Select the full trace in the existing three-probe identity. This
uses the same root sample for the slice and the reference state. -/
theorem coupled_root (c : Cut G) (x : V) (hx : x ∉ c.removed) (i : Fin p)
    (K : ChildState c x D) :
    let T := checkerboardRootInputCoefficient c x hx K
    ∃ R : gaussianGraphSiteSample G D p x → Sample (Fin p × (Fin (RowsAt c x D) × InputsAt c x D)),
      MeasurePreserving R (gaussianGraphSiteLaw G D p x) (law _) ∧
      (∀ u, checkerboardSliceSample c x hx i u = closedRowBlock i (R u)) ∧
      ∀ u, gaussianProbeTrace T (checkerboardFullSample c x hx u) = closedTracedProbe T (R u) := by
  intro T
  obtain ⟨R, hr, hi, he⟩ := checkerboardGraphRootRay_slice c x hx i K K K 0 1 0
  refine ⟨R, hr, hi, fun u ↦ ?_⟩
  have h := he u
  simp only [zero_mul, one_mul, zero_add, add_zero, checkerboardRootRayBlocks, zero_smul,
    ite_self] at h
  rw [closedTracedProbe_eq_closedWeightedProbe]
  simpa only [T, closedWeightedProbe, gaussianProbeTrace, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul] using h

theorem reference_probe (c : Cut G) (x : V) (hx : x ∉ c.removed) (i : Fin p)
    (K : ChildState c x D) (hk : 2 < RowsAt c x D)
    (hT : (checkerboardRootInputCoefficient c x hx K).PosSemidef)
    (ht : (checkerboardRootInputCoefficient c x hx K).trace = 1) :
    ProbeBounds (gaussianGraphSiteLaw G D p x) (checkerboardSliceSample c x hx i)
      (fun u ↦ gaussianProbeTrace (checkerboardRootInputCoefficient c x hx K)
        (checkerboardFullSample c x hx u)) (p * RowsAt c x D) := by
  obtain ⟨R, hR, hi, he⟩ := coupled_root c x hx i K
  rw [funext hi, funext he]
  exact block_probe i hk hR hT ht

/-- The ordinary matrix and trace terms of fd:eq:checker6AB at fixed
exterior. The Haar factor for the selected legs is already included. -/
structure RowBounds (D o a j : ℕ) (μ : Measure Ω)
    (g : Ω → Sample (Fin (a * D ^ o) × I)) (r s : Ω → ℝ) : Prop where
  matrix : ∀ {S : Type} [Fintype S] (B : S → Matrix I I ℂ),
    let f := fun u ↦ probeSum D o a B (g u) / |r u * s u|
    Integrable f μ ∧ (∫ u, f u ∂μ) ≤ bornMatrix D o (a * D ^ o) j * ∑ i, ‖B i‖ ^ 2
  scalar : ∀ B : Matrix I I ℂ, B.trace = 0 →
    let f := fun u ↦ gaussianProbeTrace B (g u) ^ 2 / |r u * s u|
    Integrable f μ ∧ (rowFactor D o (a * D ^ o) : ℝ) * (∫ u, f u ∂μ) ≤
      bornScalar D o (a * D ^ o) j * ‖B‖ ^ 2

theorem row_bounds [NeZero D] (ho : 0 < o) (hk : 3 < a * D ^ o)
    {g : Ω → Sample (Fin (a * D ^ o) × I)} {r s : Ω → ℝ}
    (hr : ProbeBounds μ g r (a * D ^ o)) (hs : ProbeBounds μ g s j) :
    RowBounds D o a j μ g r s := by
  constructor
  · intro S _ B
    exact matrix_pair ho (by omega) B hr.matrix hs.matrix
  intro B hb
  obtain ⟨hi, h⟩ := scalar_pair B hb hr hs
  have hf : (0 : ℝ) ≤ rowFactor D o (a * D ^ o) := by exact_mod_cast factor_nonneg D o hk
  refine ⟨hi, (mul_le_mul_of_nonneg_left h hf).trans_eq ?_⟩
  rw [← mul_assoc, scalar_price]

theorem rows_at_lower (hD : 7 ≤ D) (c : Cut G) (x : V) (hs : x ∈ c.selectedEndpoints) :
    3 < RowsAt c x D := by
  have h := row_lower hD (c.selectedEndpoints_profile_pos x hs) true (c.profile x).2
  simpa only [RowsAt, localRows, minRows, ↓reduceIte, one_mul, add_comm (c.profile x).1,
    pow_add] using h

abbrev rootDensity (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (U : Finset V) :=
  checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState A U)

theorem root_density (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (U : Finset V) (h : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    (rootDensity c x hx A U).PosSemidef ∧ (rootDensity c x hx A U).trace = 1 := by
  exact ⟨checkerboardRootInputCoefficient_posSemidef c x hx _
    ((c.fullDeletion x).cutState_posSemidef A U), checkerboardRootInputCoefficient_trace c x hx A U h⟩

/-- The measured numerator and active trace use only block i. The
reference trace at the same exterior retains all p blocks. -/
theorem measured_rows (hD : 7 ≤ D) (c : Cut G) (x : V) (hs : x ∈ c.selectedEndpoints)
    (hx : x ∉ c.removed) (i : Fin p) (A A₀ : SiteRows G D p) (U : Finset V)
    (h : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (h₀ : ((c.fullDeletion x).cutGram A₀ U).trace ≠ 0) :
    RowBounds D (c.profile x).1 (D ^ (c.profile x).2) (p * RowsAt c x D)
      (gaussianGraphSiteLaw G D p x) (checkerboardSliceSample c x hx i)
      (fun u ↦ gaussianProbeTrace (rootDensity c x hx A U) (checkerboardSliceSample c x hx i u))
      (fun u ↦ gaussianProbeTrace (rootDensity c x hx A₀ U) (checkerboardFullSample c x hx u)) := by
  let : NeZero D := ⟨by omega⟩
  have hk := rows_at_lower hD c x hs
  obtain ⟨ha, ht⟩ := root_density c x hx A U h
  obtain ⟨ha₀, ht₀⟩ := root_density c x hx A₀ U h₀
  refine row_bounds (c.selectedEndpoints_profile_pos x hs) hk ?_ ?_
  · exact full_probe (lt_trans (by decide) hk)
      (checkerboardSliceSample_measurePreserving c x hx i) ha ht
  exact reference_probe c x hx i _ (lt_trans (by decide) hk) ha₀ ht₀

/-- At an unmeasured root both denominators use the full tensor, with
no requirement that their input densities agree. -/
theorem unmeasured_rows (hD : 7 ≤ D) (c : Cut G) (x : V) (hs : x ∈ c.selectedEndpoints)
    (hx : x ∉ c.removed) (A A₀ : SiteRows G D p) (U : Finset V) (hp : 0 < p)
    (h : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (h₀ : ((c.fullDeletion x).cutGram A₀ U).trace ≠ 0) :
    RowBounds D (c.profile x).1 (p * D ^ (c.profile x).2) (p * RowsAt c x D)
      (gaussianGraphSiteLaw G D p x) (checkerboardFullSample c x hx)
      (fun u ↦ gaussianProbeTrace (rootDensity c x hx A U) (checkerboardFullSample c x hx u))
      (fun u ↦ gaussianProbeTrace (rootDensity c x hx A₀ U) (checkerboardFullSample c x hx u)) := by
  let : NeZero D := ⟨by omega⟩
  have hk : 3 < p * D ^ (c.profile x).2 * D ^ (c.profile x).1 := by
    rw [mul_assoc]
    exact (rows_at_lower hD c x hs).trans_le (Nat.le_mul_of_pos_left _ hp)
  have hg := checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx
  obtain ⟨ha, ht⟩ := root_density c x hx A U h
  obtain ⟨ha₀, ht₀⟩ := root_density c x hx A₀ U h₀
  rw [RowsAt, ← mul_assoc]
  exact row_bounds (c.selectedEndpoints_profile_pos x hs) hk
    (full_probe (lt_trans (by decide) hk) hg ha ht)
    (full_probe (lt_trans (by decide) hk) hg ha₀ ht₀)

end PEPSProofs.ReadoutBorn.CheckerboardScale
