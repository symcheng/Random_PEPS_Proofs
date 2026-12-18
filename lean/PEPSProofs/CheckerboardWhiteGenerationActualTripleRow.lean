import PEPSProofs.CheckerboardWhiteGenerationActualFourGeometry
import PEPSProofs.CheckerboardWhiteGenerationThreeTheorem

/-! Realizing the third numerical row on three endpoints across torus seams.
A root with two neighbors already sees the entire selection. Its planar
lift supplies a suitable anchor, which may differ from the original root. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

private def tripleMasks : List ℕ :=
  [0, 1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 129]

private theorem tripleMask_rotate (turns : Fin 4) (m : ℕ) (hm : m ∈ tripleMasks) :
    whiteFourRotateMask turns m ∈ tripleMasks := by
  have check : tripleMasks.all (fun k ↦ decide (whiteFourRotateMask turns k ∈ tripleMasks)) = true := by
    fin_cases turns <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check m hm)

private theorem tripleMask_sparse (dirs : Finset (Fin 8)) (h : dirs.card ≤ 1) :
    (∑ i ∈ dirs, (2 : ℕ) ^ i.val) ∈ tripleMasks := by
  rcases Nat.eq_zero_or_pos dirs.card with hz | hn
  · rw [Finset.card_eq_zero.mp hz, Finset.sum_empty]
    decide +kernel
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show dirs.card = 1 by omega)
  rw [Finset.sum_singleton]
  fin_cases i <;> decide +kernel

private def tripleLift (i j : Fin 8) : Finset (ℤ × ℤ) :=
  {0, whiteFourKingOffset i, whiteFourKingOffset j}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem tripleLift_anchor (i j : Fin 8) :
    ∃ p ∈ tripleLift i j, whiteFourMaskAt (tripleLift i j) p ∈ tripleMasks := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem tripleLift_box (i j : Fin 8) (p : ℤ × ℤ) (hp : p ∈ tripleLift i j) :
    inOffsetBox 4 p := by
  simp only [tripleLift, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · unfold inOffsetBox
    decide +kernel
  · fin_cases i <;> unfold inOffsetBox <;> decide +kernel
  · fin_cases j <;> unfold inOffsetBox <;> decide +kernel

private theorem tripleMask_anchor {L : ℕ} (hL : 12 < L) (pts : Finset (TorusVertex L L))
    (hCard : pts.card = 3) : ∃ x ∈ pts, whiteFourTorusMaskAt pts x ∈ tripleMasks := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < pts.card)
  by_cases hd : (whiteFourTorusDirections pts a).card ≤ 1
  · exact ⟨a,ha,tripleMask_sparse _ hd⟩
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (lt_of_not_ge hd)
  have h0 : torusOffset a 0 = a := by apply Prod.ext <;> simp [torusOffset]
  have hRep : (tripleLift i j).image (torusOffset a) = pts := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.image_subset_iff.mpr
      intro p hp
      simp only [tripleLift, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rwa [h0]
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp hj).2
    · have hInj : Set.InjOn (torusOffset a) (tripleLift i j) := by
        intro p hp q hq he
        exact torusOffset_inj_of_inBox (by omega) a (tripleLift_box i j p hp) (tripleLift_box i j q hq) he
      rw [hCard, Finset.card_image_of_injOn hInj]
      have hNot : (0 : ℤ × ℤ) ∉ ({whiteFourKingOffset i, whiteFourKingOffset j} : Finset (ℤ × ℤ)) := by
        simp [Ne.symm (whiteFourOffset_ne_zero i), Ne.symm (whiteFourOffset_ne_zero j)]
      change 3 ≤ (insert 0 ({whiteFourKingOffset i, whiteFourKingOffset j} : Finset (ℤ × ℤ))).card
      rw [Finset.card_insert_of_notMem hNot, Finset.card_pair (whiteFourOffset_injective.ne hij)]
  obtain ⟨p,hp,hm⟩ := tripleLift_anchor i j
  rw [← hRep]
  refine ⟨torusOffset a p, Finset.mem_image_of_mem _ hp, ?_⟩
  rwa [whiteFour_torus_mask_lift hL a _ (tripleLift_box i j) p hp]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem tripleMask_excludes_four (c : Fin 8) (m : ℕ) (hm : m ∈ tripleMasks) :
    ∀ indices ∈ whiteFourNewPatterns c, whiteFourVisible c m ≠ whiteFourSelection c indices := by
  have check : tripleMasks.all (fun k ↦ (whiteFourNewPatterns c).all fun indices ↦
      decide (whiteFourVisible c k ≠ whiteFourSelection c indices)) = true := by
    fin_cases c <;> decide +kernel
  intro indices hi
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check m hm) indices hi)

private theorem tripleMask_price (c : Fin 8) (m : ℕ) (flags : List ℕ) (hm : m ∈ tripleMasks)
    (hLen : flags.length = (generationOuterPositions c).length) (hFlags : ∀ f ∈ flags, f ≤ 2)
    (hVisible : flags.map (· == 1) = whiteFourVisible c m) :
    ∃ cost, generationLocalPrice c 2 flags = some cost ∧ cost ≤ 5530288815632 := by
  have hSub : tripleMasks.all (fun k ↦ decide (k ∈ whiteFourMasks)) = true := by decide +kernel
  have hFour := of_decide_eq_true (List.all_eq_true.mp hSub m hm)
  have hCount : (whiteFourVisible c m).count true = flags.count 1 := by
    rw [← hVisible]
    simp only [List.count_eq_countP, List.countP_map, beq_true, Function.comp_def]
  apply whiteTriple_all_prices_le c flags hLen hFlags
  rcases whiteFour_mask_cover c m hFour with hOne | ⟨hTwo,i,j,hs,he⟩ | ⟨indices,hi,he⟩
  · exact Or.inl (hCount ▸ hOne)
  · exact Or.inr ⟨hCount.symm.trans hTwo,i,j,hs,hVisible.trans he⟩
  · exact (tripleMask_excludes_four c m hm indices hi he).elim

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- On three actual selected endpoints the projected rotated mask always
admits the sparse or two-site sector bound at some selected root. -/
theorem whiteTriple_actual_torus_price_le (hL : 12 < L) (old : Cut (torusGraph L L))
    (hCard : (old.selected.image Prod.fst).card = 3)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationLocalPrice c 2 (whiteGeneration_actual_flags old x c turns) = some cost ∧
      cost ≤ 5530288815632 := by
  obtain ⟨x,hx,hMask⟩ := tripleMask_anchor hL _ hCard
  obtain ⟨c,turns,hProfile,hArms⟩ := whiteGeneration_actual_case (by omega) old x hx (hFresh x hx)
  obtain ⟨cost,hPrice,hBound⟩ := tripleMask_price c _ _ (tripleMask_rotate turns _ hMask)
    (whiteGeneration_actual_flags_length old x c turns)
    (whiteGeneration_actual_flags_le old x c turns) (whiteFour_actual_flags_project old x c turns)
  exact ⟨x,hx,c,turns,cost,hProfile,hArms,hPrice,hBound⟩

end PEPSProofs.CheckerboardWhiteGeneration
