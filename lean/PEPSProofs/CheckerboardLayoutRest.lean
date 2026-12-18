import PEPSProofs.CheckerboardLayoutMinimum

/-! Identify the remaining arms and characterize the singleton exit. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

local notation "Pt" => ℤ × ℤ

theorem cbSuffix_diff {α : Type*} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (j : ℕ) (hj : j < xs.length) :
    xs.toFinset \ insert xs[j] (xs.take j).toFinset = (xs.drop (j+1)).toFinset := by
  have he : insert xs[j] (xs.take j).toFinset = (xs.take (j+1)).toFinset := by
    rw [List.take_succ_eq_append_getElem hj]
    ext y
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton, or_comm]
  rw [he]
  have hd := (List.nodup_append.mp (show (xs.take (j+1) ++ xs.drop (j+1)).Nodup by
    rwa [List.take_append_drop])).2.2
  ext y
  have hm : y ∈ xs ↔ y ∈ xs.take (j+1) ∨ y ∈ xs.drop (j+1) := by
    rw [← List.mem_append, List.take_append_drop]
  simp only [Finset.mem_sdiff, List.mem_toFinset, hm]
  exact ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, fun ht ↦ hd y ht y h rfl⟩⟩

omit [Fact (2 < L)] in
theorem cbSuffix_arms (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (j : ℕ) (hj : j < order.length) :
    let J := cbOrderInputs c x i turns ha order ho
    let done := (order.take j).toFinset.image (starTorusChart x turns)
    let y := starTorusChart x turns order[j]
    y ∈ J.val \ done ∧
    J.val \ insert y done = (order.drop (j+1)).toFinset.image (starTorusChart x turns) := by
  intro J done y
  have hn := cbOrder_nodup hL x i turns order ho
  have hi : j < (order.map (starTorusChart x turns)).length := by simpa using hj
  have hb := cbList_mem _ hn j hi
  have he := cbSuffix_diff _ hn j hi
  rw [List.getElem_map, ← List.map_take, cbOrder_image _ (order.take j)] at hb he
  rw [← List.map_drop, cbOrder_image (starTorusChart x turns) (order.drop (j+1))] at he
  exact ⟨hb, he⟩

theorem cbSuffix_last {α : Type*} [DecidableEq α] (A B : Finset α) (y : α) (hy : y ∈ A \ B) :
    A \ B = {y} ↔ A \ insert y B = ∅ := by
  have h : A \ insert y B = (A \ B).erase y := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [h]
  refine ⟨fun he ↦ by simp [he], fun he ↦ ?_⟩
  rw [← Finset.insert_erase hy, he, Finset.insert_empty]

omit [Fact (2 < L)] in
theorem cbSuffix_skip (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (j : ℕ) (hj : j < order.length) :
    let J := cbOrderInputs c x i turns ha order ho
    let done := (order.take j).toFinset.image (starTorusChart x turns)
    let y := starTorusChart x turns order[j]
    skipWhiteEmpty c x J.val done y =
      cbSkip (decide (spectators c x = ∅)) order (order.take j).reverse := by
  intro J done y
  obtain ⟨hb, he⟩ := cbSuffix_arms hL c x i turns ha order ho j hj
  apply Bool.eq_iff_iff.mpr
  rw [skipWhiteEmpty, cbSkip, List.length_reverse, List.length_take_of_le hj.le,
    decide_eq_true_eq, cbSuffix_last _ _ _ hb, he]
  simp

omit [Fact (2 < L)] in
theorem cbSuffix_unit (c : Cut (TG)) (x : TV) (outer : List Layout.Site)
    (order prior : List Pt) (localCount : ℕ)
    (h : cbSkip (decide (spectators c x = ∅)) order prior = true) :
    cbRemaining outer order prior = 1 ∧ cbLayoutFar c localCount = 1 := by
  simp only [cbSkip, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  have hc : (c.selected.image Prod.fst).card ≤ 1 := by
    have ht : c.selected.image Prod.fst ⊆ {x} := by
      intro y hy
      by_contra hn
      have he : y ∈ spectators c x := Finset.mem_erase.mpr ⟨by simpa using hn, hy⟩
      rw [h.1] at he
      contradiction
    simpa using Finset.card_le_card ht
  simp [cbRemaining, h.2, cbLayoutFar, Nat.sub_eq_zero_of_le hc]

theorem cbSuffix_product (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (j : ℕ) (hj : j < order.length) :
    let J := cbOrderInputs c x i turns ha order ho
    let done := (order.take j).toFinset.image (starTorusChart x turns)
    let y := starTorusChart x turns order[j]
    (∏ v ∈ J.val \ insert y done, beta true 1 (c.profile v).2) =
      cbRemaining (cbTableSites i (whiteGeneration_actual_flags c x i turns)) order (order.take j).reverse := by
  intro J done y
  have hs := List.drop_sublist (j+1) order
  have hd := cbOrder_sub ho hs
  have hi := cbOrder_prior c x i turns ha order ho _ hs
  have hn : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  have hnd := hn.sublist (hs.trans (List.mem_sublists.mp ho))
  rw [(cbSuffix_arms hL c x i turns ha order ho j hj).2,
    Finset.prod_image ((cbTable_arm_inj hL x i turns).mono hd), cbRemaining, List.length_reverse,
    List.length_take_of_le hj.le, ← List.prod_toFinset _ hnd]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rw [(cbBlack_profile hL hEven phase c hw x hx i turns ha J b
    (List.mem_toFinset.mp (hd hb)) (hi (Finset.mem_image_of_mem _ hb))).1]

end PEPSProofs.ReadoutBorn
