import PEPSProofs.FrontierGaussianReadout
import PEPSProofs.FiveFullReadout
import PEPSProofs.TorusPrefixTheorem
import PEPSProofs.TorusContraction
import TNLean.PEPS.TorusSingletonRegion

/-! From the actual local sector estimates to the torus response and cross-ratio. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected torusIncidentLegEquiv
  incidentEdgeEquivNeighborFinset)

namespace PEPSProofs

open FrontierFive

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

noncomputable def fiveFrontierDecayExponent : ℝ := -Real.log (49 / 50) / 2
noncomputable def fiveFrontierDecayConstant : ℝ := 50 * (49 / 50 : ℝ) ^ (-(1 / 2) : ℝ)

theorem fiveFrontierDecayExponent_pos : 0 < fiveFrontierDecayExponent := by
  unfold fiveFrontierDecayExponent
  have h := Real.log_neg (show (0 : ℝ) < 49 / 50 by norm_num) (by norm_num)
  linarith

theorem fiveFrontierDecayConstant_pos : 0 < fiveFrontierDecayConstant := by
  unfold fiveFrontierDecayConstant
  positivity

noncomputable def torusNeighborOrder (v : TorusVertex L L) : Fin 4 ≃ (torusGraph L L).neighborFinset v :=
  (torusIncidentLegEquiv v).trans (incidentEdgeEquivNeighborFinset (torusGraph L L) v)

theorem torus_degree_four (v : TorusVertex L L) : (torusGraph L L).degree v = 4 := by
  simpa only [SimpleGraph.degree, Fintype.card_coe, Fintype.card_fin] using
    (Fintype.card_congr (torusNeighborOrder v)).symm

/-- The remaining local estimates, stated on the actual cut law and the
original pair of activity profiles. -/
def FiveFullLocalSectorEstimates (L p : ℕ) [NeZero L] [Fact (1 < L)] : Prop :=
  ∀ (U : Finset (TorusVertex L L)) (w : TorusVertex L L), w ∉ U →
    Cut.LocalSectorBounds w (fun c : Cut (torusGraph L L) ↦ c.observedErrorMean (p := p) U (insert w U))

theorem fiveFull_singleSite_of_localSectorBounds (hp : 1 < p)
    (hlocal : FiveFullLocalSectorEstimates L p) :
    FiveFullSingleSiteDecay L p fiveFrontierDecayConstant fiveFrontierDecayExponent := by
  intro U v w hvw hv hw
  have hc : (torusGraph L L).Connected := torusGraph_connected
  let d := (torusGraph L L).dist v w
  let t := d - 1
  have hd : 0 < d := hc.pos_dist_of_ne hvw
  have htd : t + 1 = d := by dsimp only [t]; omega
  have ht : t + 1 ≤ (torusGraph L L).dist w v := by rw [htd, SimpleGraph.dist_comm]
  have hv' : v ∉ insert w U := by simp [hv, hvw]
  refine (gaussian_mean_trace_decay hp torus_degree_four w v (torusNeighborOrder v) U (insert w U)
    hv hv' t ht (hlocal U w hw)).trans_eq ?_
  have hr : (t : ℝ) / 2 = -(1 / 2 : ℝ) + (d : ℝ) / 2 := by
    have he : (t : ℝ) + 1 = d := by exact_mod_cast htd
    linarith
  change 50 * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) =
    fiveFrontierDecayConstant * Real.exp (-fiveFrontierDecayExponent * (d : ℝ))
  have hrpow : (49 / 50 : ℝ) ^ ((d : ℝ) / 2) = Real.exp (-fiveFrontierDecayExponent * (d : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 49 / 50), fiveFrontierDecayExponent]
    congr 1
    ring
  rw [hr, Real.rpow_add (by norm_num : (0 : ℝ) < 49 / 50), hrpow, fiveFrontierDecayConstant, mul_assoc]

theorem fiveFull_crossRatio_of_localSectorBounds (hp : 1 < p)
    (hlocal : FiveFullLocalSectorEstimates L p) (U : Finset (TorusVertex L L))
    (v w : TorusVertex L L) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    let μ := gaussianGraphLaw (torusGraph L L) 5 p
    let q := gaussianGraphCrossRatio (G := torusGraph L L) (D := 5) (p := p) U v w
    let d := (torusGraph L L).dist v w
    let bound := (2 * ((p : ℝ) / (p - 1)) + 1) * fiveFrontierDecayConstant *
      (49 / 50 : ℝ) ^ ((d : ℝ) / 2)
    ((∫ x, |q x - 1| ∂μ) + ∫ x, |Real.log (q x)| ∂μ) ≤ bound ∧
    (∫ x, gaussianCavityDistance U (insert w U) v x ∂μ) ≤ bound := by
  let d := (torusGraph L L).dist v w
  let κ := (p : ℝ) / (p - 1)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hrate : Real.exp (-fiveFrontierDecayExponent * (d : ℝ)) = (49 / 50 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [fiveFrontierDecayExponent, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 49 / 50)]
    congr 1
    ring
  have hm := fiveFull_singleSite_of_localSectorBounds hp hlocal U v w hvw hv hw
  change _ ≤ fiveFrontierDecayConstant * Real.exp (-fiveFrontierDecayExponent * (d : ℝ)) at hm
  rw [hrate] at hm
  have hresp := gaussianGraph_crossRatio_bound (G := torusGraph L L) (D := 5) (by decide) hp U v w hv hvw
  have hR : 0 ≤ fiveFrontierDecayConstant * (49 / 50 : ℝ) ^ ((d : ℝ) / 2) := by
    exact mul_nonneg fiveFrontierDecayConstant_pos.le (Real.rpow_nonneg (by norm_num) _)
  have h1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * κ by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show 2 * κ ≤ 2 * κ + 1 by linarith) hR
  have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * κ + 1 by linarith) hR
  exact ⟨hresp.2.2.trans (h1.trans (by simpa only [mul_assoc] using h2)),
    hm.trans (by simpa only [one_mul, mul_assoc] using h3)⟩

end PEPSProofs
