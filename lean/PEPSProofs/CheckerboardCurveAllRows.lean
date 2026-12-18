import PEPSProofs.CheckerboardCurveHigherLocal
import PEPSProofs.CheckerboardWardTorus

/-! The empty-spectator estimate of fd:eq:checker6emptysite. The measured
singleton uses separate moment estimates at p = 2 and p ≥ 3. The other
profiles use the ordinary row comparison. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar

variable {p L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

/-- Uniform comparison for a measured singleton, whether or not the
two physical dimensions in the reference estimate exhaust the input. -/
theorem cbCurve_singleton_rows (hp : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (H U B : Finset TV) (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed) (hs : spectators c x = ∅)
    (hu : x ∈ U) (hb : x ∈ B) (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hm : x ∈ H) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0) :
    checkerboardLocalMean 6 c x hx H U B p cbTotal ≤
      (checkerboardCurvature (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardInputMean 6 c x hx H U B p false := by
  obtain ⟨h3, hw⟩ := cbWard_three_ordinary hEven phase H hH c x hm ho ht
  have hn := fun v hv ↦ (hw v hv).2
  rcases hp.eq_or_lt with he | hp'
  · subst p
    exact cbCurve_curvature c x hx H U B hu hb hm ho ht h3 hU hB hn
      (cbCurve_slices_of_trace_one c x hx H U B hs ho ht hm hu hb h3 hU hB hn
        cbCurve_trace_one_six)
  refine (HigherWard.measured_singleton c x hx H U B hp' hs ho ht hm hu hb h3 hU hB hn).trans
    (mul_le_mul_of_nonneg_right ?_ (checkerboard_input_nonneg _ _ _ _ _ _ _))
  rw [checkerboardCurvature, ite_eq_left ⟨decide_eq_true hm, ho, ht⟩, singletonCurvature_prices.2.1]
  norm_num

/-- Every non-detached profile without spectators on an even torus.
The history is a subset of one color and the two regions may differ. -/
theorem checkerboard_signed_empty_rows (hp : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (H U B : Finset TV) (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints)
    (hf : (c.freshNeighbors x).Nonempty) (hs : spectators c x = ∅)
    (hu : x ∈ U) (hb : x ∈ B) (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B) :
    checkerboardCutMean 6 c H U B p ≤
      (signedPrice (checkerboardSevenBlack hEven phase x) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardInputMean 6 c x hx H U B p true := by
  let _ : NeZero p := ⟨by omega⟩
  have ho := c.selectedEndpoints_profile_pos x hsel
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by
    have hsum := c.profile_fresh_sum x
    rw [torus_degree_four x] at hsum
    have hpos := Finset.card_pos.mpr hf
    omega
  have hle := (checkerboard_physical_prices (decide (x ∈ H))
    (checkerboardSevenBlack hEven phase x) (fun he ↦ hH x (of_decide_eq_true he)) _ _ ho ht).2.2.2
  rw [← checkerboard_local_mean_total hp c x hx H U B hu hb,
    checkerboard_input_mean_no_spectators hp c x hx hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (checkerboard_input_nonneg _ _ _ _ _ _ _))
  by_cases h : x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0
  · exact cbCurve_singleton_rows hp hEven phase H U B hH c x hx hs hu hb hU hB h.1 h.2.1 h.2.2
  exact cbCurve_ordinary_rows c x hx H U B hp hs ho h hu hb

end PEPSProofs.ReadoutBorn
