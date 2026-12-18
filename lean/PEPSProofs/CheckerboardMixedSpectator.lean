import PEPSProofs.CheckerboardMixedCauchy

/-! The root may be an unmeasured black vertex. Use its actual row count, retaining the original plan on all spectators. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn


open FrontierFive (Cut)
open CheckerboardStar FrontierHaar

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

def cbMixedColor (black : V → Bool) (y : V) := if y = x then decide (x ∈ H) else black y

theorem cbMixed_boundary (black : V → Bool) (hsel : x ∈ c.selectedEndpoints)
    (P : CBStart c (cbMixedColor x H black)) :
    boundaryFactor (cbStartList P) =
      (haar (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 : ℝ) *
        cbWardSpectatorFactor c black x := by
  have hp := cbStart_price P
  have hf := Finset.mul_prod_erase c.selectedEndpoints
    (fun y ↦ (endpointHaar c (cbMixedColor x H black) y : ℝ)) hsel
  have hroot : cbMixedColor x H black x = decide (x ∈ H) := by simp [cbMixedColor]
  have he : cbWardSpectatorFactor c (cbMixedColor x H black) x =
      cbWardSpectatorFactor c black x := by
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp only [endpointHaar, cbMixedColor, ite_eq_right (Finset.mem_erase.mp hy).1]
  rw [← he, ← hroot]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  exact hp.trans (congrArg (4 * ·) hf.symm)

def CbMixedScalarProbe (r : ℕ) (θ C : ℝ) : Prop :=
  ∀ h : H → Fin r,
    let μ := gaussianGraphLaw G 6 r
    let q := cbWardScalarScore c x hx H U B θ h
    Integrable q μ ∧ (∫ z, q z ∂μ) ≤
      6 * C * ∫ z, checkerboardInputScore c x hx H U B false h z ∂μ

theorem cbMixed_scalar_endpoint {r : ℕ} (hr : 1 < r) (black : V → Bool) (hsel : x ∈ c.selectedEndpoints)
    (hH : ∀ v ∈ H, black v = true) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (θ : ℝ) (j : ℕ) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    CbMixedScalarProbe c x hx H U B r θ (cbMixedScalarMoment j / rows m o t) →
    CbMixedEndpoint c x hx H U B r false θ
      (cbMixedScalarFactor m o t * cbWardSpectatorFactor c black x * cbMixedScalarMoment j) := by
  intro m o t hprobe h μ q
  let b := cbMixedColor x H black
  let P := checkerboardStartingPlanRows hr c b
  let Q := checkerboardStartingPlan c b
  have hle : boundaryFactor (cbStartList P) ≤ boundaryFactor (cbStartList Q) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
    exact (cbStart_price_le P).trans_eq (cbStart_price Q).symm
  have hb : ∀ v ∈ H, b v = true := by
    intro v hv
    by_cases he : v = x
    · subst v
      simp [b, cbMixedColor, hv]
    simp [b, cbMixedColor, he, hH v hv]
  have hn : 0 ≤ boundaryFactor (cbStartList Q) := by
    rw [cbMixed_boundary c x H black hsel Q]
    refine mul_nonneg (cbMixed_haar_nonneg _ _ _) (prod_nonneg fun y _ ↦ ?_)
    exact_mod_cast endpointHaar_nonneg c black y
  obtain ⟨hi, hl⟩ := cbWard_scalar_haar c b P x hx H U B hb (hU hsel) (hB hsel) hU hB θ h (hprobe h).1
  have he := cbWard_scalar_factor hr c x hx H U B (hU hsel) (hB hsel) θ h
  refine ⟨(hi.const_mul (1 / 6 : ℝ)).congr (he.mono fun _ hz ↦ hz.symm), ?_⟩
  unfold q
  rw [integral_congr_ae he, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((hl.trans
    (mul_le_mul_of_nonneg_right hle
      (integral_nonneg (cbWard_scalar_score c x hx H U B (hU hsel) (hB hsel) θ h).2))).trans
    (mul_le_mul_of_nonneg_left (hprobe h).2 hn)) (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans_eq ?_
  rw [cbMixed_boundary c x H black hsel Q]
  unfold cbMixedScalarFactor m o t
  ring

theorem cbMixed_scalar_of_probes {r : ℕ} (hr : 1 < r) (black : V → Bool) (hsel : x ∈ c.selectedEndpoints)
    (hH : ∀ v ∈ H, black v = true) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := rows m o t
    CbMixedScalarProbe c x hx H U B r 1 (cbMixedScalarMoment k / k) →
    CbMixedScalarProbe c x hx H U B r 0 (cbMixedScalarMoment (rows false o t) / k) →
    checkerboardLocalMean 6 c x hx H U B r cbScalar ≤
      checkerboardScalarRate m o t * (cbWardSpectatorFactor c black x * checkerboardInputMean 6 c x hx H U B r false) := by
  intro m o t k ha hf
  exact cbMixed_scalar_mean c x hx H U B hr black hsel (hU hsel) (hB hsel) hne
    (cbMixed_scalar_endpoint c x hx H U B hr black hsel hH hU hB 1 k ha)
    (cbMixed_scalar_endpoint c x hx H U B hr black hsel hH hU hB 0 (rows false o t) hf)

end PEPSProofs.ReadoutBorn
