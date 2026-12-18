import PEPSProofs.AmplitudeFinitePowersDecode
import PEPSProofs.AmplitudeFinitePowersWeighted

/-! Fourth moment of the uncorrected partition function on both punctured domains. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
open Domain

theorem Domain.fourth (t : Domain L) (hD : 576 ≤ D) :
    (∫ x, partition t.active x ^ 4 ∂law L D) ≤
      Real.exp (864 + spinCost 4 * t.size * (D : ℝ)⁻¹ ^ 4) := by
  have : Fact (2 < L) := ⟨t.side⟩
  refine (partition_spin t.active 4).trans ?_
  have hp : 0 ≤ spinCost 4 := by unfold spinCost; positivity
  by_cases hL : 7 ≤ L
  · refine (pinned_energy (k := 4) hL t.root_inactive (NeZero.pos D) hD).trans ?_
    refine Real.exp_le_exp.mpr (le_add_of_nonneg_of_le (by norm_num) ?_)
    have hn := t.card_le
    gcongr
  · let T := pinned t.active (1 : Equiv.Perm (Fin 4))
    have hc : T.card ≤ 24 ^ 36 := by
      have hl : Fintype.card TV ≤ 36 := by
        rw [Fintype.card_congr (rowMajorIndex L), Fintype.card_fin]
        exact Nat.mul_le_mul (by omega : L ≤ 6) (by omega : L ≤ 6)
      refine (Finset.card_le_univ T).trans ?_
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hl
    have hq : (D : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
    calc
      _ ≤ ∑ _ ∈ T, (1 : ℝ) := Finset.sum_le_sum fun σ _ ↦
        (spin_jumps (G := TG) (NeZero.pos D) σ).trans (pow_le_one₀ (by positivity) hq)
      _ = (T.card : ℝ) := by simp
      _ ≤ (24 : ℝ) ^ 36 := by exact_mod_cast hc
      _ ≤ Real.exp 24 ^ 36 := pow_le_pow_left₀ (by norm_num) (by
        linarith only [Real.add_one_le_exp 24]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr (le_add_of_le_of_nonneg (by norm_num) (by positivity))

def fourthCost (n D : ℕ) := 864 + spinCost 4 * n * (D : ℝ)⁻¹ ^ 4

theorem Domain.raw_moments (t : Domain L) (hD : 576 ≤ D) :
    CorrectedMoments (law L D) (t.P D) (partition t.active) (fourthCost t.size D) 1 := by
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  obtain ⟨hz, he⟩ := partition_energy (G := TG) (D := D) t.active
  refine ⟨hi, hr, hz, (partition_moment t.active 4).1, ?_, t.fourth hD, ?_⟩
  · refine (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)).trans ?_
    · unfold fourthCost spinCost
      positivity
    rw [he]
    exact le_trans (by simp [ReadoutBorn.supportBoundaryCount]) (Finset.single_le_sum
      (f := fun A ↦ (D : ℝ)⁻¹ ^ ReadoutBorn.supportBoundaryCount TG A)
      (fun _ _ ↦ by positivity) (Finset.empty_mem_powerset _))
  · have hzm := hz.mul_bdd hi.aestronglyMeasurable (c := 1) (by
      filter_upwards [hr] with x hx
      exact (Real.norm_of_nonneg hx.1).le.trans hx.2)
    rw [one_mul]
    refine integral_mono_ae hzm hz ?_
    filter_upwards [hr] with x hx
    exact mul_le_of_le_one_right (sq_nonneg _) hx.2

def magnetCost (n D : ℕ) := 144 + ((n : ℝ) + 1) * stepCost (D : ℝ)⁻¹

theorem Domain.original_lower (t : Domain L) (hD : 576 ≤ D) :
    Real.exp (-(2 * magnetCost t.size D + fourthCost t.size D)) ≤
      ∫ x, 1 - t.P D x ∂law L D := by
  have hm := t.raw_moments hD
  have hn : 0 ≤ (∫ x, 1 - t.P D x ∂law L D) :=
    integral_nonneg_of_ae (hm.purity_range.mono fun _ hx ↦ sub_nonneg.mpr hx.2)
  have hw := t.weighted_impurity (D := D) (by omega)
  simp only [mul_sub, mul_one, integral_sub hm.second_integrable hm.switch_integrable] at hw
  apply le_of_mul_le_mul_right _ (Real.exp_pos (fourthCost t.size D))
  refine le_trans ?_ (hm.cauchy.trans (mul_le_mul_of_nonneg_left hm.fourth_upper hn))
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hw 2)
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  unfold magnetCost
  exact le_of_eq (by congr 1; push_cast; ring)

end PEPSProofs.AmplitudeFinitePowers
