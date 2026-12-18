import PEPSProofs.AmplitudeFinitePowersPropagation
import PEPSProofs.AmplitudeFinitePowersPuncture

/-! A volume-uniform lower bound for the original-law impurity weighted by the squared partition function. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {q : ℝ} {W χ ψ : Finset V → ℝ}

variable {D : ℕ} [NeZero D] {U : Finset V} {v : V}

omit [NeZero D] in
theorem magnet_energy (hv : v ∉ U) :
    magnet G (D : ℝ)⁻¹ (insert v U) v =
      2 * energy G D U.powerset - energy G D (insert v U).powerset := by
  unfold magnet energy
  rw [Finset.sum_powerset_insert hv, Finset.sum_powerset_insert hv]
  have hs : (∑ A ∈ U.powerset, spinSign v A * (D : ℝ)⁻¹ ^ supportBoundaryCount G A) =
      ∑ A ∈ U.powerset, (D : ℝ)⁻¹ ^ supportBoundaryCount G A := by
    refine Finset.sum_congr rfl fun A ha ↦ ?_
    have hn : v ∉ A := fun h ↦ hv (Finset.mem_powerset.mp ha h)
    simp [spinSign, hn]
  rw [hs]
  simp only [spinSign, Finset.mem_insert_self, ↓reduceIte, neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem weighted_identity (hv : v ∉ U) :
    (∫ x, partition U x ^ 2 * (1 - cavityP U v x) ∂gaussianGraphLaw G D 1) =
      magnet G (D : ℝ)⁻¹ (insert v U) v := by
  obtain ⟨hi, he⟩ := partition_energy (G := G) (D := D) U
  simp only [mul_sub, mul_one]
  rw [integral_sub hi (weighted_cavity_integrable U v), he, switch_energy hv, magnet_energy hv]
  ring

open Domain

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- This bound includes arbitrarily large volumes but retains the weight Z². -/
theorem Domain.weighted_impurity (t : Domain L) (hD : 2 ≤ D) :
    Real.exp (-(144 + ((t.size : ℝ) + 1) * stepCost (D : ℝ)⁻¹)) ≤
      ∫ x, partition t.active x ^ 2 * (1 - t.P D x) ∂law L D := by
  have : Fact (2 < L) := ⟨t.side⟩
  obtain ⟨w, hw⟩ := t.punctured
  have hu : (D : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by exact_mod_cast hD)
  have hc : ((insert t.root t.active).card : ℝ) ≤ (t.size : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem t.root_inactive]
    exact_mod_cast Nat.add_le_add_right t.card_le 1
  refine le_trans ?_ (le_of_eq (integral_congr_ae
    (show (fun x ↦ partition t.active x ^ 2 * (1 - cavityP t.active t.root x)) =ᵐ[law L D]
      (fun x ↦ partition t.active x ^ 2 * (1 - t.P D x)) from ?_)))
  · rw [weighted_identity t.root_inactive]
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (magnet_lower (by positivity) hu hw t.root)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hc (by unfold stepCost; positivity)) _
  · filter_upwards [t.cavity (D := D)] with x hx
    rw [hx]

end PEPSProofs.AmplitudeFinitePowers
