import PEPSProofs.CheckerboardWhiteGenerationFourLayouts

/-! The choice of anchor for any four white endpoints in the planar king graph. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open scoped BigOperators

/-- White king-neighbour directions seen from a chosen endpoint. -/
def whiteFourNeighbourDirections (pts : Finset (ℤ × ℤ)) (a : ℤ × ℤ) : Finset (Fin 8) :=
  Finset.univ.filter fun i ↦ a + whiteFourKingOffset i ∈ pts

/-- The king mask of an endpoint in a given white selection. -/
def whiteFourMaskAt (pts : Finset (ℤ × ℤ)) (a : ℤ × ℤ) : ℕ :=
  ∑ i ∈ whiteFourNeighbourDirections pts a, 2 ^ i.val

/-- Distinct direction indices yield distinct fine-coordinate offsets. -/
theorem whiteFourOffset_injective : Function.Injective whiteFourKingOffset := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The current site is excluded from the king-neighbour directions. -/
theorem whiteFourOffset_ne_zero (i : Fin 8) : whiteFourKingOffset i ≠ 0 := by
  fin_cases i <;> decide +kernel

/-- The reverse of any king-neighbour direction is in the same offset list. -/
theorem whiteFourOffset_neg (i : Fin 8) : ∃ j : Fin 8, whiteFourKingOffset j = -whiteFourKingOffset i := by
  fin_cases i <;> decide +kernel

/-- Every mask with at most one direction belongs to the verified family. -/
theorem whiteFour_sparse_mask (dirs : Finset (Fin 8)) (h : dirs.card ≤ 1) :
    (∑ i ∈ dirs, (2 : ℕ) ^ i.val) ∈ whiteFourMasks := by
  obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp h
  by_cases hm : i ∈ dirs
  · have hEq : dirs = {i} := Finset.Subset.antisymm hi (Finset.singleton_subset_iff.mpr hm)
    rw [hEq, Finset.sum_singleton]
    fin_cases i <;> decide +kernel
  · have hEmpty : dirs = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hm ((Finset.mem_singleton.mp (hi hj)) ▸ hj)
    rw [hEmpty, Finset.sum_empty]
    decide +kernel

private def whiteFourNormalized (i j : Fin 8) (base : ℤ × ℤ) (k : Fin 8) : Finset (ℤ × ℤ) :=
  {0, whiteFourKingOffset i, whiteFourKingOffset j, base + whiteFourKingOffset k}

private def whiteFourGeometryCheck (i j : Fin 8) : Bool :=
  ([0,whiteFourKingOffset i,whiteFourKingOffset j] : List (ℤ × ℤ)).all fun base ↦
    (List.finRange 8).all fun k ↦
      let pts := whiteFourNormalized i j base k
      decide (pts.card = 4 → ∃ a ∈ pts, whiteFourMaskAt pts a ∈ whiteFourMasks)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteFour_geometry_checked (i j : Fin 8) : whiteFourGeometryCheck i j = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem whiteFour_geometry_from_checks (i j k : Fin 8) (base : ℤ × ℤ)
    (hb : base = 0 ∨ base = whiteFourKingOffset i ∨ base = whiteFourKingOffset j)
    (hCard : (whiteFourNormalized i j base k).card = 4) :
    ∃ a ∈ whiteFourNormalized i j base k, whiteFourMaskAt (whiteFourNormalized i j base k) a ∈ whiteFourMasks := by
  have h := whiteFour_geometry_checked i j
  have hBase : base ∈ ([0,whiteFourKingOffset i,whiteFourKingOffset j] : List (ℤ × ℤ)) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hb
  have hK : k ∈ List.finRange 8 := List.mem_finRange k
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h base hBase) k hK) hCard

private theorem whiteFour_mask_translate (pts : Finset (ℤ × ℤ)) (a b : ℤ × ℤ) :
    whiteFourMaskAt (pts.image fun x ↦ x - a) (b - a) = whiteFourMaskAt pts b := by
  unfold whiteFourMaskAt
  congr 1
  ext i
  simp only [whiteFourNeighbourDirections, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [show b - a + whiteFourKingOffset i = (b + whiteFourKingOffset i) - a by abel]
  constructor
  · rintro ⟨x,hx,he⟩
    rwa [show x = b + whiteFourKingOffset i from sub_left_injective he] at hx
  · exact fun h ↦ ⟨_,h,rfl⟩

/-- Every planar four-white selection has an endpoint in the finite family
used by the fourth-row arithmetic, including when it is disconnected. -/
theorem whiteFour_choose_planar_anchor (pts : Finset (ℤ × ℤ)) (hCard : pts.card = 4) :
    ∃ a ∈ pts, whiteFourMaskAt pts a ∈ whiteFourMasks := by
  by_contra! hNone
  have hDense (a : ℤ × ℤ) (ha : a ∈ pts) : 1 < (whiteFourNeighbourDirections pts a).card := by
    by_contra! h
    exact hNone a ha (whiteFour_sparse_mask _ h)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < pts.card)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (hDense a ha)
  let p := a + whiteFourKingOffset i
  let q := a + whiteFourKingOffset j
  have hp : p ∈ pts := (Finset.mem_filter.mp hi).2
  have hq : q ∈ pts := (Finset.mem_filter.mp hj).2
  have hpa : p ≠ a := by
    intro h
    exact whiteFourOffset_ne_zero i (add_left_cancel (h.trans (add_zero a).symm))
  have hqa : q ≠ a := by
    intro h
    exact whiteFourOffset_ne_zero j (add_left_cancel (h.trans (add_zero a).symm))
  have hpq : p ≠ q := fun h ↦ hij (whiteFourOffset_injective (add_left_cancel h))
  let prior : Finset (ℤ × ℤ) := {a,p,q}
  have hPriorCard : prior.card = 3 := by
    have h : a ∉ ({p,q} : Finset (ℤ × ℤ)) := by simp [Ne.symm hpa, Ne.symm hqa]
    show (insert a ({p,q} : Finset (ℤ × ℤ))).card = 3
    rw [Finset.card_insert_of_notMem h, Finset.card_pair hpq]
  obtain ⟨r,hr,hrDistinct⟩ := Finset.exists_mem_notMem_of_card_lt_card (show prior.card < pts.card by
    omega)
  have hAll : insert r prior = pts := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [prior, Finset.insert_subset_iff, ha, hp, hq] using hr
    · rw [Finset.card_insert_of_notMem hrDistinct, hPriorCard, hCard]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by have := hDense r hr; omega :
    0 < (whiteFourNeighbourDirections pts r).card)
  let w := r + whiteFourKingOffset k
  have hw : w ∈ pts := (Finset.mem_filter.mp hk).2
  have hwr : w ≠ r := by
    intro h
    exact whiteFourOffset_ne_zero k (add_left_cancel (h.trans (add_zero r).symm))
  have hwPrior : w ∈ prior := by
    rw [← hAll, Finset.mem_insert] at hw
    exact hw.resolve_left hwr
  obtain ⟨k', hk'⟩ := whiteFourOffset_neg k
  have hrw : r - a = (w - a) + whiteFourKingOffset k' := by dsimp [w]; rw [hk']; abel
  have hwChoice : w - a = 0 ∨ w - a = whiteFourKingOffset i ∨ w - a = whiteFourKingOffset j := by
    simp only [prior, Finset.mem_insert, Finset.mem_singleton] at hwPrior
    rcases hwPrior with h | h | h
    · exact Or.inl (by rw [h, sub_self])
    · exact Or.inr (Or.inl (by rw [h]; exact add_sub_cancel_left a _))
    · exact Or.inr (Or.inr (by rw [h]; exact add_sub_cancel_left a _))
  have hTranslated : pts.image (fun x ↦ x - a) = whiteFourNormalized i j (w-a) k' := by
    rw [← hAll]
    simp only [prior, Finset.image_insert, Finset.image_singleton, sub_self, p, q, add_sub_cancel_left,
      whiteFourNormalized, ← hrw]
    ext x
    simp [or_comm, or_left_comm]
  have hTCard : (whiteFourNormalized i j (w-a) k').card = 4 := by
    rw [← hTranslated, Finset.card_image_of_injective _ sub_left_injective, hCard]
  obtain ⟨x,hx,hGood⟩ := whiteFour_geometry_from_checks i j k' (w-a) hwChoice hTCard
  rw [← hTranslated, Finset.mem_image] at hx
  obtain ⟨x',hx',rfl⟩ := hx
  rw [← hTranslated, whiteFour_mask_translate] at hGood
  exact hNone x' hx' hGood

end PEPSProofs.CheckerboardWhiteGeneration
