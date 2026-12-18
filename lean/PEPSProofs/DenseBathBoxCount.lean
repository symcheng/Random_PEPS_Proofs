import PEPSProofs.ReadoutContourCountWideDilation
import TNLean.PEPS.TorusLatticeGraph

/-! Counting traced sites and outward edges for the translated boxes in
`ext:thm:densebath`. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private def boxPoint {L : ℕ} (a : TorusVertex L L) (i j : ℕ) : TorusVertex L L :=
  (a.1 + i, a.2 + j)

/-- A support vertex is within a box offset of either a bath vertex of the
support or the occupied endpoint of an outward edge. Counting these offsets
gives the translated-square bound, also for boxes that wrap around the torus. -/
theorem torus_card_le_box_mul_bath_add_boundary {L k : ℕ} [NeZero L] [Fact (1 < L)]
    (S bath : Finset (TorusVertex L L))
    (hBath : ∀ a : TorusVertex L L, ∃ i j : Fin k,
      (a.1 + (i.val : ZMod L), a.2 + (j.val : ZMod L)) ∈ bath) :
    S.card ≤ k ^ 2 * ((S ∩ bath).card + supportBoundaryCount (torusGraph L L) S) := by
  let G := torusGraph L L
  let boundary := S.filter fun v ↦ (G.neighborFinset v \ S).Nonempty
  let targets := (S ∩ bath) ∪ boundary
  have hBoundary : boundary.card ≤ supportBoundaryCount G S := by
    calc
      _ = ∑ _v ∈ boundary, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ boundary, (G.neighborFinset v \ S).card := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hv).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hTargets : targets.card ≤ (S ∩ bath).card + supportBoundaryCount G S :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hBoundary _)
  let offsets : Finset (Fin k × Fin k) := Finset.univ
  let anchor (q : TorusVertex L L × (Fin k × Fin k)) : TorusVertex L L :=
    (q.1.1 - (q.2.1.val : ZMod L), q.1.2 - (q.2.2.val : ZMod L))
  have hCover : S ⊆ (targets.product offsets).image anchor := by
    intro a ha
    have hWitness : ∃ (i j : ℕ), i < k ∧ j < k ∧ boxPoint a i j ∈ targets := by
      by_contra hNone
      have hAvoid (i j : ℕ) (hi : i < k) (hj : j < k) : boxPoint a i j ∉ targets :=
        fun hmem ↦ hNone ⟨i, j, hi, hj, hmem⟩
      have hStep (i j : ℕ) (hi : i < k) (hj : j < k) (hin : boxPoint a i j ∈ S)
          (z : TorusVertex L L) (hadj : G.Adj (boxPoint a i j) z) : z ∈ S := by
        by_contra hz
        apply hAvoid i j hi hj
        apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        exact ⟨hin, ⟨z, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hz⟩⟩⟩
      obtain ⟨i, j, hFound⟩ := hBath a
      have hk : 0 < k := (Nat.zero_le i.val).trans_lt i.isLt
      have hRow (x : ℕ) (hx : x < k) : boxPoint a x 0 ∈ S := by
        induction x with
        | zero => simpa [boxPoint] using ha
        | succ x ih =>
          have hPrev : x < k := Nat.lt_of_succ_lt hx
          apply hStep x 0 hPrev hk (ih hPrev)
          simpa only [boxPoint, Nat.cast_zero, Nat.cast_succ, add_zero, ← add_assoc] using
            (torusGraph_adj_right (a.1 + (x : ZMod L)) a.2)
      have hColumn (y : ℕ) (hy : y < k) : boxPoint a i.val y ∈ S := by
        induction y with
        | zero => exact hRow i.val i.isLt
        | succ y ih =>
          have hPrev : y < k := Nat.lt_of_succ_lt hy
          apply hStep i.val y i.isLt hPrev (ih hPrev)
          simpa only [boxPoint, Nat.cast_succ, ← add_assoc] using
            (torusGraph_adj_up (a.1 + (i.val : ZMod L)) (a.2 + (y : ZMod L)))
      exact hAvoid i.val j.val i.isLt j.isLt (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hColumn j.val j.isLt, hFound⟩))
    obtain ⟨i, j, hi, hj, hin⟩ := hWitness
    refine Finset.mem_image.mpr ⟨(boxPoint a i j, (⟨i, hi⟩, ⟨j, hj⟩)),
      Finset.mem_product.mpr ⟨hin, Finset.mem_univ _⟩, ?_⟩
    exact Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
  calc
    S.card ≤ ((targets.product offsets).image anchor).card := Finset.card_le_card hCover
    _ ≤ (targets.product offsets).card := Finset.card_image_le
    _ = k ^ 2 * targets.card := by simp [offsets, pow_two, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hTargets

/-- The bath-site lower bound in the manuscript, with coefficients
`1 / k²` for support size and `1` for boundary size. -/
theorem torus_bath_card_lower_bound {L k : ℕ} [NeZero L] [Fact (1 < L)]
    (S bath : Finset (TorusVertex L L)) (hk : 0 < k)
    (hBath : ∀ a : TorusVertex L L, ∃ i j : Fin k,
      (a.1 + (i.val : ZMod L), a.2 + (j.val : ZMod L)) ∈ bath) :
    (S.card : ℝ) / (k : ℝ) ^ 2 - supportBoundaryCount (torusGraph L L) S ≤ (S ∩ bath).card := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (pow_pos hk' 2)).mpr
  rw [mul_comm]
  exact_mod_cast torus_card_le_box_mul_bath_add_boundary S bath hBath

end PEPSProofs.ReadoutBorn
