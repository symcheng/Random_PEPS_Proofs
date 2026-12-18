import PEPSProofs.ReadoutWickPeeling
import PEPSProofs.ReadoutWickRootSpins

/-! Each ambient Wick field appears once in the rooted spin sums,
with its own value at the root. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem mem_wickSupportFields_iff {S : Finset V} {σ : V → WickSpin} :
    σ ∈ wickSupportFields S ↔ (∀ x ∈ S, σ x ∈ wickSpinStates) ∧ (∀ x ∉ S, σ x = 1) := by
  simp only [wickSupportFields, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sum_wickSupportFields_fixed_root (f : (V → WickSpin) → ℝ) (S : Finset V) {r : V} (hr : r ∈ S)
    {t : WickSpin} (ht : t ∈ wickSpinStates) :
    (∑ σ ∈ (wickSupportFields S).filter (fun σ ↦ σ r = t), f σ) =
      ∑ σ ∈ S.pi (rootedWickChoices r t), f (spinAt S σ) := by
  classical
  let restrict (σ : V → WickSpin) : ∀ v ∈ S, WickSpin := fun v _ ↦ σ v
  have hExtend (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) : spinAt S (restrict σ) = σ := by
    funext v
    by_cases hv : v ∈ S
    · exact dite_eq_left hv
    · exact (dite_eq_right hv).trans ((mem_wickSupportFields_iff.mp hσ).2 v hv).symm
  refine Finset.sum_nbij' restrict (spinAt S) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hField, hRoot⟩ := Finset.mem_filter.mp hσ
    apply Finset.mem_pi.mpr
    intro v hv
    change σ v ∈ rootedWickChoices r t v
    by_cases hEq : v = r
    · subst v
      simp [rootedWickChoices, hRoot]
    · simpa only [rootedWickChoices, ite_eq_right hEq] using (mem_wickSupportFields_iff.mp hField).1 v hv
  · intro σ hσ
    have hChoices := Finset.mem_pi.mp hσ
    have hRoot : σ r hr = t := by simpa [rootedWickChoices] using hChoices r hr
    apply Finset.mem_filter.mpr
    refine ⟨mem_wickSupportFields_iff.mpr ⟨?_, ?_⟩, (dite_eq_left hr).trans hRoot⟩
    · intro v hv
      rw [spinAt, dite_eq_left hv]
      by_cases hEq : v = r
      · subst v
        simpa only [hRoot] using ht
      · simpa only [rootedWickChoices, ite_eq_right hEq] using hChoices v hv
    · intro v hv
      exact dite_eq_right hv
  · intro σ hσ
    exact hExtend σ (Finset.mem_filter.mp hσ).1
  · intro σ _
    funext v hv
    exact dite_eq_left hv
  · intro σ hσ
    rw [hExtend σ (Finset.mem_filter.mp hσ).1]

theorem sum_wickInteriorWeight_fixed_root (d : ℝ) (S : Finset V) {r : V} (hr : r ∈ S)
    {t : WickSpin} (ht : t ∈ wickSpinStates) :
    (∑ σ ∈ (wickSupportFields S).filter (fun σ ↦ σ r = t), wickInteriorWeight G d S σ) =
      rootedWickSpinSum G d S r t (fun _ _ ↦ 1) := by
  rw [sum_wickSupportFields_fixed_root _ S hr ht]
  simp only [wickInteriorWeight, rootedWickSpinSum, supportSpinSum, Finset.prod_const_one, one_mul]

/-- Sum the ambient support fields by their root values. Restriction to
the support and extension by the identity are inverse on each fiber. -/
theorem wickInteriorWeight_sum_eq_rootedWickSpinSum (d : ℝ) (S : Finset V) {r : V} (hr : r ∈ S) :
    ∑ σ ∈ wickSupportFields S, wickInteriorWeight G d S σ =
      ∑ t ∈ wickSpinStates, rootedWickSpinSum G d S r t (fun _ _ ↦ 1) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → WickSpin ↦ σ r)
    (fun σ hσ ↦ (mem_wickSupportFields_iff.mp hσ).1 r hr)]
  exact Finset.sum_congr rfl fun _ ht ↦ sum_wickInteriorWeight_fixed_root G d S hr ht

/-- Each one-predecessor site costs `K(d)` and each two-predecessor site
costs `K(d²)`. The root has exactly 21 possible states. -/
theorem wickInteriorWeight_sum_le {r : V} {S : Finset V} {k : ℕ} (hp : RootedPeeling G r S k)
    {d : ℝ} (hd : 1 ≤ d) :
    (∑ σ ∈ wickSupportFields S, wickInteriorWeight G d S σ) ≤
      (21 : ℝ) * spinCharge d ^ k * spinCharge (d ^ 2) ^ (S.card - 1 - k) := by
  classical
  rw [wickInteriorWeight_sum_eq_rootedWickSpinSum G d S (rootedPeeling_root_card G hp).1]
  calc
    _ ≤ ∑ _ ∈ wickSpinStates, spinCharge d ^ k * spinCharge (d ^ 2) ^ (S.card - 1 - k) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      simpa using rootedWickSpinSum_le G hp hd t (fun _ _ ↦ 1)
        (c := 1) (u := 1) (by simp) le_rfl (by norm_num) (by simp)
    _ = _ := by simp [wickSpinStates_card, nsmul_eq_mul, mul_assoc]

end PEPSProofs.ReadoutBorn
