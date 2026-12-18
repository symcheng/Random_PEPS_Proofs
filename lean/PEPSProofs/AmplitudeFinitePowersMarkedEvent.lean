import PEPSProofs.AmplitudeFinitePowersMarkedCut

/-! A finite prescribed set of crossing edges costs one factor of D⁻¹ per crossing. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {q : ℝ} {W χ ψ : Finset V → ℝ}

theorem marked_nonneg (hq : 0 ≤ q) (R B : Finset (Edge G)) (A : Finset V) :
    0 ≤ markedWeight q R B A := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  unfold spinMark spinBond
  split_ifs <;> positivity

variable {D k : ℕ} {R B : Finset (Edge G)} {T : Finset (Finset V)}

theorem energy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (T : Finset (Finset V)) :
    0 ≤ energy G D T :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem marked_total (hD : (D : ℝ)⁻¹ ≤ 1 / 2) (S : Finset V) (R B : Finset (Edge G)) :
    (∑ A ∈ S.powerset, markedWeight (D : ℝ)⁻¹ R B A) ≤ energy G D S.powerset := by
  have hc : SignCharacter (fun _ : Finset V ↦ 1) := ⟨fun _ ↦ 1, by simp, by simp⟩
  have h := dominated_bonds S (by positivity) hD R B Finset.univ _ hc
  simpa only [one_mul, bond_product, markedWeight, energy] using (le_abs_self _).trans h

theorem marked_part (hD : (D : ℝ)⁻¹ ≤ 1 / 2) (ht : T ⊆ S.powerset)
    (hk : ∀ A ∈ T, k ≤ (R ∩ wickBoundaryEdges G A).card) (B : Finset (Edge G)) :
    energy G D (T.filter fun A ↦ R ∩ wickBoundaryEdges G A = B) ≤
      2 ^ R.card * (D : ℝ)⁻¹ ^ k * energy G D S.powerset := by
  have hq : 0 ≤ (D : ℝ)⁻¹ := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (marked_total hD S R B) (by positivity))
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset (fun A ↦ R ∩ wickBoundaryEdges G A = B) T).trans ht) (fun A _ _ ↦ mul_nonneg (by positivity)
      (marked_nonneg hq R B A)))
  refine Finset.sum_le_sum fun A ha ↦ ?_
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp ha
  subst B
  refine (mark_restore _ R A).symm.le.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hq (by linarith) (hk A hm)) (by positivity)) (marked_nonneg hq _ _ _)

theorem marked_event (hD : (D : ℝ)⁻¹ ≤ 1 / 2) (ht : T ⊆ S.powerset)
    (hk : ∀ A ∈ T, k ≤ (R ∩ wickBoundaryEdges G A).card) :
    energy G D T ≤ (2 ^ R.card) ^ 2 * (D : ℝ)⁻¹ ^ k * energy G D S.powerset := by
  have hm : ∀ A ∈ T, R ∩ wickBoundaryEdges G A ∈ R.powerset :=
    fun _ _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_left
  unfold energy
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.sum_le_sum (fun B _ ↦ marked_part hD ht hk B)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
  push_cast
  unfold energy
  ring

end PEPSProofs.AmplitudeFinitePowers
