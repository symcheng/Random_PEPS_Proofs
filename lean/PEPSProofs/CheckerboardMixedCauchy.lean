import PEPSProofs.CheckerboardWardSpectator
import PEPSProofs.CheckerboardLocalMoments

/-! The two one-denominator estimates of fd:eq:checker6AB imply the bound for the joint draw, history by history. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn


open FrontierFive (Cut)
open CheckerboardStar

theorem cbMixed_kernel {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (t : ℝ) :
    0 ≤ cbWardKernel a b 1 * q * (t * t) - 2 * q * t + cbWardKernel a b 0 * q := by
  have he : cbWardKernel a b 1 * q * (t * t) - 2 * q * t + cbWardKernel a b 0 * q =
      q / (a * b) * (b * t - a) ^ 2 := by
    simp only [cbWardKernel, one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add]
    field_simp
    ring
  rw [he]
  exact mul_nonneg (div_nonneg hq (mul_pos ha hb).le) (sq_nonneg _)

theorem cbMixed_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b q : Ω → ℝ) (hp : ∀ᵐ z ∂μ, 0 < a z ∧ 0 < b z) (hq : ∀ z, 0 ≤ q z)
    (hi : Integrable q μ)
    (hu : Integrable (fun z ↦ cbWardKernel (a z) (b z) 1 * q z) μ)
    (hf : Integrable (fun z ↦ cbWardKernel (a z) (b z) 0 * q z) μ) :
    (∫ z, q z ∂μ) ^ 2 ≤ (∫ z, cbWardKernel (a z) (b z) 1 * q z ∂μ) *
      ∫ z, cbWardKernel (a z) (b z) 0 * q z ∂μ := by
  let u := fun z ↦ cbWardKernel (a z) (b z) 1 * q z
  let f := fun z ↦ cbWardKernel (a z) (b z) 0 * q z
  have hn (t : ℝ) : 0 ≤ (∫ z, u z ∂μ) * (t * t) + (-(2 * ∫ z, q z ∂μ)) * t +
      ∫ z, f z ∂μ := by
    have hd : Integrable (fun z ↦ u z * (t * t) - 2 * q z * t) μ :=
      (hu.mul_const _).sub ((hi.const_mul _).mul_const _)
    rw [neg_mul, ← sub_eq_add_neg, ← integral_mul_const, ← integral_const_mul,
      ← integral_mul_const, ← integral_sub (hu.mul_const _) ((hi.const_mul _).mul_const _),
      ← integral_add hd hf]
    exact integral_nonneg_of_ae (hp.mono fun z hz ↦ cbMixed_kernel hz.1 hz.2 (hq z) t)
  have hd := discrim_le_zero hn
  unfold discrim u f at hd
  linarith only [hd]

theorem cbMixed_sqrt_price {q u f C A B : ℝ} (hu : 0 ≤ u) (hf : 0 ≤ f) (hc : 0 ≤ C)
    (hs : q ^ 2 ≤ u * f) (ha : u ≤ C * A) (hb : f ≤ C * B) :
    q ≤ C * Real.sqrt (A * B) := by
  apply le_trans (Real.le_sqrt_of_sq_le (hs.trans (mul_le_mul ha hb hf (hu.trans ha))))
  rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

def CbMixedEndpoint (r : ℕ) (keep : Bool) (θ C : ℝ) : Prop :=
  ∀ h : H → Fin r,
    let μ := gaussianGraphLaw G 6 r
    let q := cbWardMixedScore c x hx H U B keep θ h
    Integrable q μ ∧ (∫ z, q z ∂μ) ≤
      C * ∫ z, checkerboardInputScore c x hx H U B keep h z ∂μ

theorem cbMixed_endpoint_price {r : ℕ} (hr : 1 < r) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B)
    (keep : Bool) {p A F : ℝ} (hp : 0 ≤ p)
    (ha : CbMixedEndpoint c x hx H U B r keep 1 (p * A))
    (hf : CbMixedEndpoint c x hx H U B r keep 0 (p * F)) (h : H → Fin r) :
    let μ := gaussianGraphLaw G 6 r
    (∫ z, checkerboardLocalScore 6 c x hx H U B r (cbWardSquare keep) h z ∂μ) ≤
      p * Real.sqrt (A * F) * ∫ z, checkerboardInputScore c x hx H U B keep h z ∂μ := by
  intro μ
  let q := checkerboardLocalScore 6 c x hx H U B r (cbWardSquare keep) h
  have hq (z) : 0 ≤ q z := by
    unfold q checkerboardLocalScore
    rw [cbWard_square_eq]
    exact mul_nonneg (checkerboard_squares_weight c x hx _ H U B h hu)
      (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  have ht := cbWard_trace_positive_rows hr c x hx H U hu h
  have hn (θ : ℝ) : 0 ≤ ∫ z, cbWardMixedScore c x hx H U B keep θ h z ∂μ :=
    integral_nonneg_of_ae (ht.mono fun z hz ↦
      mul_nonneg (div_nonneg (mul_pos hz.1 hz.2).le (sq_nonneg _)) (hq z))
  have hs := cbMixed_cauchy _ _ q ht hq
    (cbWard_score_integrable_rows hr c x hx hsel H U B hu hb keep h).1 (ha h).1 (hf h).1
  have hw : 0 ≤ ∫ z, checkerboardInputScore c x hx H U B keep h z ∂μ :=
    integral_nonneg (cbWard_input_nonneg c x hx H U B keep h)
  rw [mul_right_comm p]
  refine cbMixed_sqrt_price (hn 1) (hn 0) (mul_nonneg hp hw) hs ?_ ?_
  · rw [mul_right_comm p]
    exact (ha h).2
  rw [mul_right_comm p]
  exact (hf h).2

theorem cbMixed_local_price {r : ℕ} (hr : 1 < r) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B)
    (keep : Bool) {p A F : ℝ} (hp : 0 ≤ p)
    (ha : CbMixedEndpoint c x hx H U B r keep 1 (p * A))
    (hf : CbMixedEndpoint c x hx H U B r keep 0 (p * F)) :
    checkerboardLocalMean 6 c x hx H U B r (cbWardSquare keep) ≤
      p * Real.sqrt (A * F) * checkerboardInputMean 6 c x hx H U B r keep := by
  unfold checkerboardLocalMean checkerboardInputMean
  rw [← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun h _ ↦ cbMixed_endpoint_price c x hx H U B hr hsel hu hb keep hp ha hf h)
    (by positivity)

def cbMixedMatrixFactor (m : Bool) (o t : ℕ) :=
  (haar m o t : ℝ) * (1 - 1 / (rows m o t : ℝ) ^ 2)

def cbMixedScalarFactor (m : Bool) (o t : ℕ) := (haar m o t : ℝ) / rows m o t

def cbMixedScalarMoment (j : ℕ) := (inverseSecond j : ℝ) * (1 + 2 / (j : ℝ))

theorem cbMixed_haar_nonneg (m : Bool) (o t : ℕ) : 0 ≤ (haar m o t : ℝ) := by
  unfold haar
  split <;> positivity

theorem cbMixed_matrix_nonneg (m : Bool) (o t : ℕ) : 0 ≤ cbMixedMatrixFactor m o t := by
  have hk : 0 < rows m o t := by cases m <;> simp [rows, physicalRows]
  have he : 1 ≤ (rows m o t : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  exact mul_nonneg (cbMixed_haar_nonneg m o t)
    (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le he)).mpr he))

theorem cbMixed_matrix_mean {r : ℕ} (hr : 1 < r) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let p := cbMixedMatrixFactor m o t
    CbMixedEndpoint c x hx H U B r true 1 (p * inverseSecond (rows m o t)) →
    CbMixedEndpoint c x hx H U B r true 0 (p * inverseSecond (rows false o t)) →
    checkerboardLocalMean 6 c x hx H U B r cbMatrix ≤
      checkerboardMatrixRate m o t * checkerboardInputMean 6 c x hx H U B r true := by
  intro m o t p ha hf
  have he : ¬ (m = true ∧ o = 1 ∧ t = 0) :=
    fun h ↦ hne ⟨of_decide_eq_true h.1, h.2⟩
  rw [checkerboardMatrixRate, ite_eq_right he]
  exact cbMixed_local_price c x hx H U B hr hsel hu hb true (cbMixed_matrix_nonneg m o t) ha hf

theorem cbMixed_scalar_mean {r : ℕ} (hr : 1 < r) (black : V → Bool) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let p := cbMixedScalarFactor m o t * cbWardSpectatorFactor c black x
    CbMixedEndpoint c x hx H U B r false 1 (p * cbMixedScalarMoment (rows m o t)) →
    CbMixedEndpoint c x hx H U B r false 0 (p * cbMixedScalarMoment (rows false o t)) →
    checkerboardLocalMean 6 c x hx H U B r cbScalar ≤
      checkerboardScalarRate m o t * (cbWardSpectatorFactor c black x * checkerboardInputMean 6 c x hx H U B r false) := by
  intro m o t p ha hf
  have he : ¬ (m = true ∧ o = 1 ∧ t = 0) :=
    fun h ↦ hne ⟨of_decide_eq_true h.1, h.2⟩
  have hp : 0 ≤ p := by
    refine mul_nonneg (div_nonneg (cbMixed_haar_nonneg m o t) (by positivity))
      (prod_nonneg fun y _ ↦ ?_)
    exact_mod_cast endpointHaar_nonneg c black y
  refine (cbMixed_local_price c x hx H U B hr hsel hu hb false hp ha hf).trans_eq ?_
  rw [checkerboardScalarRate, ite_eq_right he]
  dsimp only [p, cbMixedScalarFactor, cbMixedScalarMoment, cbWardSpectatorFactor]
  rw [show ∀ a b c d : ℝ, a * b * (c * d) = a * c * b * d by intros; ring]
  ring

end PEPSProofs.ReadoutBorn
