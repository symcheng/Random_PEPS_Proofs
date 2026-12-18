import PEPSProofs.TorusContourReduction
import PEPSProofs.GaussianDeletionFrobenius

/-! The response bound at `D ≥ 13` uses the Frobenius norm throughout, so
the passage from vertex deletion to the scalar probe has a uniform constant. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)
open scoped Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive

private theorem contourHigh_rate_bound : (21 / 25 : ℝ) ^ (999 / 2000 : ℝ) ≤ 917 / 1000 := by
  let r := (21 / 25 : ℝ)
  let s := (82 / 165 : ℝ)
  have hR : 0 < r := by norm_num [r]
  have hr : r ≤ 1 := by norm_num [r]
  refine (Real.rpow_le_rpow_of_exponent_ge hR hr (show s ≤ 999 / 2000 by norm_num [s])).trans ?_
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hR.le _) (show (0 : ℝ) ≤ 917 / 1000 by norm_num)
    (show (165 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    show s * ((165 : ℕ) : ℝ) = ((82 : ℕ) : ℝ) by norm_num [s], Real.rpow_natCast]
  norm_num [r]

private theorem crossRatio_firstMoments_frobenius {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hD : D ≠ 0) (U : Finset V) (v w : V) (hv : v ∉ U) (hvw : v ≠ w)
    (hgap : Integrable (gaussianCavityFrobenius U (insert w U) v) (gaussianGraphLaw G D 2)) :
    let μ := gaussianGraphLaw G D 2
    let Q := gaussianGraphCrossRatio (G := G) (D := D) (p := 2) U v w
    Integrable (fun x ↦ |Q x - 1|) μ ∧
      ((∫ x, |Q x - 1| ∂μ) + ∫ x, |Real.log (Q x)| ∂μ) ≤
        4 * ∫ x, gaussianCavityFrobenius U (insert w U) v x ∂μ := by
  intro μ Q
  let base := fun x : gaussianGraphSamples G D 2 ↦
    partialContraction (gaussianGraphRows x) (insert v U) / partialContraction (gaussianGraphRows x) U
  let added := fun x : gaussianGraphSamples G D 2 ↦
    partialContraction (gaussianGraphRows x) (insert v (insert w U)) /
      partialContraction (gaussianGraphRows x) (insert w U)
  have hp : 1 < (2 : ℕ) := by decide
  have hnot : v ∉ insert w U := by simp [hvw, hv]
  have hκ : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  obtain ⟨hrelInt, hrelBound⟩ := gaussianGraph_readout_error_bound_of_gap (G := G) hD hp
    U (insert w U) v hv hnot (fun z ↦ |z.2 / z.1 - 1|)
    (continuous_abs.measurable.comp ((measurable_snd.div measurable_fst).sub_const 1)) (fun _ ↦ abs_nonneg _)
    (fun ρ σ ↦ ‖σ - ρ‖) 2 hgap
    (fun ρ σ hρ hσ htρ htσ ↦ by
      simpa only [hκ, gaussianGraphSiteLaw] using gaussianProbe_relative_frobenius hp ρ σ hρ hσ htρ htσ)
  obtain ⟨_, hlogBound⟩ := gaussianGraph_readout_error_bound_of_gap (G := G) hD hp
    U (insert w U) v hv hnot (fun z ↦ |Real.log z.2 - Real.log z.1|)
    (continuous_abs.measurable.comp (measurable_snd.log.sub measurable_fst.log)) (fun _ ↦ abs_nonneg _)
    (fun ρ σ ↦ ‖σ - ρ‖) 2 hgap
    (fun ρ σ hρ hσ htρ htσ ↦ by
      simpa only [hκ, gaussianGraphSiteLaw] using gaussianProbe_relative_log_frobenius hp ρ σ hρ hσ htρ htσ)
  have hpos := gaussianGraph_partialContraction_ae_pos (G := G) hD hp
  have hrel : (fun x ↦ |added x / base x - 1|) =ᵐ[μ] fun x ↦ |Q x - 1| := by
    filter_upwards [hpos] with x hx
    dsimp only [base, added, Q, gaussianGraphCrossRatio]
    congr 2
    field_simp [hx U |>.ne', hx (insert v U) |>.ne', hx (insert w U) |>.ne']
  have hlog : (fun x ↦ |Real.log (added x) - Real.log (base x)|) =ᵐ[μ]
      fun x ↦ |Real.log (Q x)| := by
    filter_upwards [hpos] with x hx
    dsimp only [base, added, Q, gaussianGraphCrossRatio]
    rw [log_cross_ratio (hx _).ne' (hx _).ne' (hx _).ne' (hx _).ne']
  refine ⟨hrelInt.congr hrel, ?_⟩
  rw [← integral_congr_ae hrel, ← integral_congr_ae hlog]
  exact (add_le_add hrelBound hlogBound).trans_eq (by
    change 2 * (∫ x, gaussianCavityFrobenius U (insert w U) v x ∂μ) +
      2 * (∫ x, gaussianCavityFrobenius U (insert w U) v x ∂μ) = _
    ring)

/-- The faster decay range in the manuscript, uniform in the bond dimension. -/
theorem torusContour_response_high {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (hD : 13 ≤ D) {ρ : ℝ} (hρ : 917 / 1000 < ρ)
    (U : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D 2
    let Q := gaussianGraphCrossRatio (G := G) (D := D) (p := 2) U v w
    max (∫ x, |Q x - 1| ^ (999 / 1000 : ℝ) ∂μ) (∫ x, |Real.log (Q x)| ∂μ) ≤
      (64 + (64 : ℝ) ^ (999 / 1000 : ℝ)) * ρ ^ G.dist v w := by
  intro G μ Q
  let _ : NeZero D := ⟨by omega⟩
  let d := G.dist v w
  let t := d - 1
  let r := (21 / 25 : ℝ)
  have hc : G.Connected := torusGraph_connected
  have hd : 0 < d := (hc v w).pos_dist_of_ne hvw
  have htd : t + 1 = d := Nat.sub_add_cancel hd
  have hfar : t + 1 ≤ G.dist w v := (htd.trans G.dist_comm).le
  have hr : 0 < r := by norm_num [r]
  have hcuts (c : Cut G) (hf : c.Far w t) :
      c.gaussianErrorMean (D := D) (p := 2) U (insert w U) ≤ 4 * r ^ t := by
    simpa only [r, LargeBondFrontier.Regime.rate, Rat.cast_div, Rat.cast_ofNat] using
      LargeBondFrontier.Regime.fast.gaussianErrorMean_le hD (by decide : 2 ≤ 2)
        (torus_degree_four (L := L)) U w t c hf
  obtain ⟨hgap, hgapBound⟩ := gaussianCavityFrobenius_of_projected (D := D) (p := 2)
    (by decide) (torus_degree_four (L := L)) U (insert w U) v w t hfar (by positivity) hcuts
  obtain ⟨hInt, hFirst⟩ := crossRatio_firstMoments_frobenius (D := D) (by omega) U v w hv hvw hgap
  have hscale : r ^ (-1 / 2 : ℝ) ≤ 2 := by
    calc
      _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr (by norm_num [r]) (by norm_num)
      _ ≤ 2 := by norm_num [r, Real.rpow_neg_one]
  have hsqrt : 4 * Real.sqrt (4 * r ^ t) ≤ 16 * r ^ ((d : ℝ) / 2) := by
    have hcast : (t : ℝ) + 1 = d := by exact_mod_cast htd
    have he : (t : ℝ) * (1 / 2) = (d : ℝ) / 2 + (-1 / 2) := by linarith
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le, he, Real.rpow_add hr]
    calc
      _ = 8 * r ^ ((d : ℝ) / 2) * r ^ (-1 / 2 : ℝ) := by ring
      _ ≤ 8 * r ^ ((d : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  have hMean : ((∫ x, |Q x - 1| ∂μ) + ∫ x, |Real.log (Q x)| ∂μ) ≤
      64 * r ^ ((d : ℝ) / 2) := by
    calc
      _ ≤ _ := hFirst
      _ ≤ 4 * (16 * r ^ ((d : ℝ) / 2)) := mul_le_mul_of_nonneg_left (hgapBound.trans hsqrt) (by norm_num)
      _ = _ := by ring
  exact torusContour_fractional_of_first_moments Q hInt (by norm_num) hr (by norm_num [r]) d
    (contourHigh_rate_bound.trans hρ.le) hMean

end PEPSProofs.FrontierFive
