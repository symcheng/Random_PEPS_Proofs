import PEPSProofs.AmplitudeFinitePowersGrid

/-! An exponential bound using the two injective encodings of a pinned configuration. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusEdgeEquiv torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

open TNLean.PEPS (IncidentEdge card_torusIncidentEdge)

def touching (S : Finset TV) : Finset (Edge TG) :=
  S.biUnion fun v ↦ (Finset.univ : Finset (IncidentEdge TG v)).image Subtype.val

theorem touching_card (S : Finset TV) : (touching S).card ≤ 4 * S.card := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ S, 4 := by
      refine Finset.sum_le_sum fun v _ ↦ Finset.card_image_le.trans ?_
      rw [Finset.card_univ, card_torusIncidentEdge]
    _ = _ := by simp [mul_comm]

variable {A S : Finset (TorusVertex L L)}

theorem gridCut_subset (b : Bool) (ha : A ⊆ S) : gridCut b A ⊆ touching S := by
  intro e he
  rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨hx, _⟩ | ⟨hy, _⟩
  · exact Finset.mem_biUnion.mpr ⟨_, ha hx, Finset.mem_image.mpr
      ⟨⟨e, Or.inl rfl⟩, Finset.mem_univ _, rfl⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨_, ha hy, Finset.mem_image.mpr
      ⟨⟨e, Or.inr rfl⟩, Finset.mem_univ _, rfl⟩⟩

theorem gridCut_weight (b : Bool) (q : ℝ) {w : TV} (hw : w ∉ S) :
    (∑ A ∈ S.powerset, (q ^ (gridCut b A).card) ^ 2) ≤
      (q ^ 2 + 1) ^ (4 * S.card) := by
  have hs : S.powerset.image (gridCut b) ⊆ (touching S).powerset := by
    intro T ht
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mpr (gridCut_subset b (Finset.mem_powerset.mp ha))
  calc
    _ = ∑ T ∈ S.powerset.image (gridCut b), (q ^ 2) ^ T.card := by
      rw [Finset.sum_image (gridCut_inj b hw)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ∑ T ∈ (touching S).powerset, (q ^ 2) ^ T.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity
    _ = (q ^ 2 + 1) ^ (touching S).card := by
      rw [← Finset.prod_const, Finset.prod_add_one]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_const _).symm
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_left (sq_nonneg _)) (touching_card S)

theorem grid_energy (D : ℕ) {w : TV} (hw : w ∉ S) :
    energy TG D S.powerset ≤ Real.exp (4 * S.card * ((D : ℝ)⁻¹ ^ 2)) := by
  let q := (D : ℝ)⁻¹
  have h : 2 * energy TG D S.powerset ≤
      (∑ A ∈ S.powerset, (q ^ (gridCut true A).card) ^ 2) +
      (∑ A ∈ S.powerset, (q ^ (gridCut false A).card) ^ 2) := by
    rw [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [← gridCut_sum, pow_add]
    simpa only [mul_assoc] using two_mul_le_add_sq
      (q ^ (gridCut true A).card) (q ^ (gridCut false A).card)
  refine le_trans (b := (q ^ 2 + 1) ^ (4 * S.card)) ?_ ?_
  · linarith only [h, gridCut_weight true q hw, gridCut_weight false q hw]
  · refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (q ^ 2)) _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rfl

end PEPSProofs.AmplitudeFinitePowers
