import PEPSProofs.TorusContourReduction

/-! The `5 ≤ D ≤ 12` response branch of `fd:thm:toruscontours`, obtained
from the certified Gaussian vertex deletion rather than polygon counting. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.FrontierFive

private theorem contourLow_rate_bound : (49 / 50 : ℝ) ^ (999 / 2000 : ℝ) ≤ 991 / 1000 := by
  let r := (49 / 50 : ℝ)
  let s := (49 / 100 : ℝ)
  have hR : 0 < r := by norm_num [r]
  have hr : r ≤ 1 := by norm_num [r]
  refine (Real.rpow_le_rpow_of_exponent_ge hR hr (show s ≤ 999 / 2000 by norm_num [s])).trans ?_
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hR.le _) (show (0 : ℝ) ≤ 991 / 1000 by norm_num)
    (show (100 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    show s * ((100 : ℕ) : ℝ) = ((49 : ℕ) : ℝ) by norm_num [s], Real.rpow_natCast]
  norm_num [r]

/-- Uniform response bound for the lower range, with one constant valid
for all bond dimensions from five through twelve. -/
theorem torusContour_response_low {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (hD : 5 ≤ D) (hD₁ : D ≤ 12) {ρ : ℝ} (hρ : 991 / 1000 < ρ)
    (U : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D 2
    let Q := gaussianGraphCrossRatio (G := G) (D := D) (p := 2) U v w
    max (∫ x, |Q x - 1| ^ (999 / 1000 : ℝ) ∂μ) (∫ x, |Real.log (Q x)| ∂μ) ≤
      (2704 + (2704 : ℝ) ^ (999 / 1000 : ℝ)) * ρ ^ G.dist v w := by
  intro G μ Q
  let d := G.dist v w
  let r := (fullExteriorRate D : ℝ)
  let c := fullExteriorExponent D
  let C := fullExteriorConstant D 1
  have hr₀ : (19 / 20 : ℝ) ≤ r := by
    by_cases h : D = 5
    · subst D; norm_num [r, fullExteriorRate]
    · have h₂ : D ≠ 2 := by omega
      have h₃ : D ≠ 3 := by omega
      have h₄ : D ≠ 4 := by omega
      norm_num [r, fullExteriorRate, h₂, h₃, h₄, h, LargeBondFrontier.rate]
  have hr₁ : r ≤ (49 / 50 : ℝ) := by
    by_cases h : D = 5
    · subst D; norm_num [r, fullExteriorRate]
    · have h₂ : D ≠ 2 := by omega
      have h₃ : D ≠ 3 := by omega
      have h₄ : D ≠ 4 := by omega
      norm_num [r, fullExteriorRate, h₂, h₃, h₄, h, LargeBondFrontier.rate]
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 19 / 20).trans_le hr₀
  have hC : 0 < C := fullExteriorConstant_pos _ _
  have hCb : C ≤ 338 := by
    have hD' : (D : ℝ) + 1 ≤ 13 := by exact_mod_cast Nat.add_le_add_right hD₁ 1
    simp only [C, fullExteriorConstant, ite_eq_left hD, show Real.sqrt (4 : ℝ) = 2 by norm_num]
    calc
      _ ≤ (13 : ℝ) ^ (2 * 1) * 2 := by gcongr
      _ = _ := by norm_num
  have hce : Real.exp c ≤ 2 := by
    have he : Real.exp c = r ^ (-1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hr]
      congr 1
      change -Real.log r / 2 = Real.log r * (-1 / 2)
      ring
    rw [he]
    calc
      _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr (hr₁.trans (by norm_num)) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hr]; linarith only [hr₀]
  have hdec : Real.exp (-c * d) ≤ (49 / 50 : ℝ) ^ ((d : ℝ) / 2) := by
    have he : Real.exp (-c * d) = r ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hr]
      congr 1
      change -(-Real.log r / 2) * d = Real.log r * ((d : ℝ) / 2)
      ring
    rw [he]
    exact Real.rpow_le_rpow hr.le hr₁ (by positivity)
  have hlocal : FixedExteriorDecay G D 2 1 C c :=
    fullObservables_fixedExteriorDecay (Or.inl ⟨rfl, hD⟩) torus_degree_four 1
  have hcav := singleSite_le_of_exteriorDecay hlocal U v w hvw hv hw
  obtain ⟨hInt, _, hfirst⟩ := gaussianGraph_crossRatio_bound (G := G) (D := D) (p := 2)
    (by omega) (by decide) U v w hv hvw
  have hMean : ((∫ x, |Q x - 1| ∂μ) + ∫ x, |Real.log (Q x)| ∂μ) ≤
      2704 * (49 / 50 : ℝ) ^ ((d : ℝ) / 2) := by
    calc
      _ ≤ 4 * ∫ x, gaussianCavityDistance U (insert w U) v x ∂μ := by norm_num at hfirst ⊢; exact hfirst
      _ ≤ 4 * (C * Real.exp c * Real.exp (-c * d)) := mul_le_mul_of_nonneg_left hcav (by norm_num)
      _ ≤ 4 * (338 * 2 * (49 / 50 : ℝ) ^ ((d : ℝ) / 2)) := by gcongr
      _ = _ := by ring
  exact torusContour_fractional_of_first_moments Q hInt (by norm_num) (by norm_num) (by norm_num) d
    (contourLow_rate_bound.trans hρ.le) hMean

end PEPSProofs.FrontierFive
