import PEPSProofs.LowCornerTypes
import PEPSProofs.FullFrontier

/-! Trace and probe constants at the three new points of the full torus. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.LowCorner

open FrontierFive

noncomputable def scale (D m : ℕ) : ℝ := (D + 1 : ℝ) ^ (2 * m) * Real.sqrt 15
noncomputable def exponent : ℝ := -Real.log (rate : ℝ) / 2

theorem exponent_pos : 0 < exponent := by
  exact div_pos (neg_pos.mpr (Real.log_neg (by norm_num [rate]) (by norm_num [rate]))) (by norm_num)

theorem scale_pos (D m : ℕ) : 0 < scale D m := by
  unfold scale
  positivity

theorem singleton_scale {D p : ℕ} (h : Pair D p) : scale D 1 * Real.exp exponent ≤ 100 := by
  have hD : (D : ℝ) ≤ 4 := by exact_mod_cast h.bounds.2.1
  have hr : 0 < (rate : ℝ) := by norm_num [rate]
  have he : Real.exp exponent ^ 2 = 50 / 49 := by
    rw [sq, ← Real.exp_add, show exponent + exponent = -Real.log (rate : ℝ) by unfold exponent; ring,
      Real.exp_neg, Real.exp_log hr]
    norm_num [rate]
  have hs : (D + 1 : ℝ) ^ (2 * 1) ≤ 25 := by
    exact (pow_le_pow_left₀ (by positivity) (show (D : ℝ) + 1 ≤ 5 by linarith) 2).trans (by norm_num)
  unfold scale
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg 15))
    (Real.exp_pos exponent).le).trans ?_
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), he]
  norm_num

section Probe

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The two readouts have separate constants. Taking a maximum preserves each one. -/
theorem probe_max (hD : D ≠ 0) (hp : 1 < p) (U : Finset V) (v w : V)
    (hv : v ∉ U) (hv' : v ≠ w) :
    let q := gaussianGraphCrossRatio (G := G) (D := D) (p := p) U v w
    let μ := gaussianGraphLaw G D p
    Integrable (fun x ↦ |q x - 1|) μ ∧ Integrable (fun x ↦ |Real.log (q x)|) μ ∧
      max (∫ x, |q x - 1| ∂μ) (∫ x, |Real.log (q x)| ∂μ) ≤
        ((p : ℝ) / (p - 1)) * ∫ x, gaussianCavityDistance U (insert w U) v x ∂μ := by
  let μ := gaussianGraphLaw G D p
  let q := gaussianGraphCrossRatio (G := G) (D := D) (p := p) U v w
  let base := fun x : gaussianGraphSamples G D p ↦
    partialContraction (gaussianGraphRows x) (insert v U) / partialContraction (gaussianGraphRows x) U
  let added := fun x : gaussianGraphSamples G D p ↦
    partialContraction (gaussianGraphRows x) (insert v (insert w U)) /
      partialContraction (gaussianGraphRows x) (insert w U)
  have hnot : v ∉ insert w U := by simp [hv', hv]
  obtain ⟨relInt, relBound⟩ := gaussianGraph_relative_insert_bound (G := G) hD hp U (insert w U) v hv hnot
  obtain ⟨logInt, logBound⟩ := gaussianGraph_log_insert_bound (G := G) hD hp U (insert w U) v hv hnot
  have hpos := gaussianGraph_partialContraction_ae_pos (G := G) hD hp
  have hrel : (fun x ↦ |added x / base x - 1|) =ᵐ[μ] fun x ↦ |q x - 1| := by
    filter_upwards [hpos] with x hx
    dsimp only [base, added, q, gaussianGraphCrossRatio]
    congr 2
    field_simp [hx U |>.ne', hx (insert v U) |>.ne', hx (insert w U) |>.ne']
  have hlog : (fun x ↦ |Real.log (added x) - Real.log (base x)|) =ᵐ[μ]
      fun x ↦ |Real.log (q x)| := by
    filter_upwards [hpos] with x hx
    dsimp only [base, added, q, gaussianGraphCrossRatio]
    rw [log_cross_ratio (hx _).ne' (hx _).ne' (hx _).ne' (hx _).ne']
  refine ⟨relInt.congr hrel, logInt.congr hlog, ?_⟩
  change max (∫ x, |q x - 1| ∂μ) (∫ x, |Real.log (q x)| ∂μ) ≤ _
  rw [← integral_congr_ae hrel, ← integral_congr_ae hlog]
  exact max_le relBound logBound

end Probe

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

def SectorDecay (L D p : ℕ) [NeZero L] [Fact (1 < L)] : Prop :=
  ∀ (U : Finset (TorusVertex L L)) (w : TorusVertex L L) (t : ℕ) (c : Cut (torusGraph L L)),
    w ∉ U → c.Far w t →
      c.gaussianErrorMean (D := D) (p := p) U (insert w U) ≤ 15 * (rate : ℝ) ^ t

theorem exterior (h : Pair D p) (hsec : SectorDecay L D p) (m : ℕ) :
    FixedExteriorDecay (torusGraph L L) D p m (scale D m) exponent := by
  have ⟨hD, _, hp, _⟩ := h.bounds
  let _ : NeZero D := ⟨by omega⟩
  exact fixedExteriorDecay_of_gaussianSectorDecay (by omega) torus_degree_four m
    (by norm_num : (0 : ℝ) ≤ 15) (by norm_num [rate] : 0 < (rate : ℝ)) hsec

/-- Both moments and the cavity distance are integrable under the original law. -/
def Response (L D p : ℕ) [NeZero L] [Fact (1 < L)] : Prop :=
  ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let q := gaussianGraphCrossRatio (G := torusGraph L L) (D := D) (p := p) U v w
    let d := (torusGraph L L).dist v w
    let r := (49 / 50 : ℝ) ^ ((d : ℝ) / 2)
    Integrable (fun x ↦ |q x - 1|) μ ∧ Integrable (fun x ↦ |Real.log (q x)|) μ ∧
      Integrable (gaussianCavityDistance U (insert w U) v) μ ∧
      max (∫ x, |q x - 1| ∂μ) (∫ x, |Real.log (q x)| ∂μ) ≤ 200 * r ∧
      (∫ x, gaussianCavityDistance U (insert w U) v x ∂μ) ≤ 100 * r

theorem response (h : Pair D p) (hsec : SectorDecay L D p) : Response L D p := by
  have ⟨hD, _, hp, _⟩ := h.bounds
  intro U v w hvw hv hw μ q d r
  have hr : Real.exp (-exponent * d) = r := by
    dsimp only [r, exponent, rate]
    push_cast
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 49 / 50)]
    congr 1
    ring
  have ht := singleSite_le_of_exteriorDecay (exterior h hsec 1) U v w hvw hv hw
  have hc : (∫ x, gaussianCavityDistance U (insert w U) v x ∂μ) ≤ 100 * r :=
    ht.trans ((mul_le_mul_of_nonneg_right (singleton_scale h) (Real.exp_pos _).le).trans_eq
      (congrArg (fun z ↦ 100 * z) hr))
  obtain ⟨ha, hb, hq⟩ := probe_max (G := torusGraph L L) (D := D) (p := p)
    (by omega) (by omega) U v w hv hvw
  have hi := integrable_gaussianCavityDistance (G := torusGraph L L) (D := D) (p := p)
    (by omega) (by omega) U (insert w U) v hv (by simp [hvw, hv])
  refine ⟨ha, hb, hi, hq.trans ?_, hc⟩
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p - 1 := by linarith
  have hp₂ : (p : ℝ) / (p - 1) ≤ 2 := (div_le_iff₀ hp₀).mpr (by linarith)
  have hr₀ : 0 ≤ r := hr ▸ (Real.exp_pos _).le
  exact ((mul_le_mul_of_nonneg_left hc (div_nonneg (Nat.cast_nonneg _) hp₀.le)).trans
    (mul_le_mul_of_nonneg_right hp₂ (by positivity))).trans_eq (by ring)

end PEPSProofs.LowCorner
