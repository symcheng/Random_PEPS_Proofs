import PEPSProofs.CheckerboardLayoutChildren

/-! Exact equality of every unrounded matrix price, including the last-arm correction. -/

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

theorem cbLast_diff {α : Type*} [DecidableEq α] (xs : List α) (b : α)
    (hn : xs.Nodup) (hl : xs.getLast? = some b) :
    xs.toFinset \ xs.dropLast.toFinset = {b} := by
  have he : xs.dropLast ++ [b] = xs := List.dropLast_append_getLast? b hl
  have hb : b ∉ xs.dropLast := by
    have hd : (xs.dropLast ++ [b]).Nodup := he.symm ▸ hn
    exact fun h ↦ (List.nodup_append.mp hd).2.2 b h b (by simp) rfl
  ext v
  have hm : v ∈ xs ↔ v ∈ xs.dropLast ∨ v = b := by
    simpa using (show v ∈ xs ↔ v ∈ xs.dropLast ++ [b] by rw [he])
  simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton, hm]
  grind

omit [Fact (2 < L)] in
theorem cbOrder_diff (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (b : Pt) (hl : order.getLast? = some b) :
    (cbOrderInputs c x i turns ha order ho).val \
      order.dropLast.toFinset.image (starTorusChart x turns) = {starTorusChart x turns b} := by
  rw [← cbOrder_image, List.map_dropLast]
  exact cbLast_diff _ _ (cbOrder_nodup hL x i turns order ho) (by simp [hl])

theorem cbBase_div (outer : List Layout.Site) (order : List Pt)
    (b : Pt) (hl : order.getLast? = some b) (ht : cbPre outer b < 3) :
    cbBase outer order / Layout.black (cbPre outer b) = cbBase outer order.dropLast := by
  have hx := (cbBlack_grid _ ht).2.2.2
  apply (div_eq_iff hx.ne').mpr
  calc
    cbBase outer order = cbBase outer (order.dropLast ++ [b]) :=
      congrArg (cbBase outer) (List.dropLast_append_getLast? b hl).symm
    _ = _ := by simp [cbBase]

theorem cbOrder_sub {i : Fin 8} {order prior : List Pt}
    (ho : order ∈ (activeCase i).2.sublists) (hp : prior.Sublist order) :
    prior.toFinset ⊆ (activeCase i).2.toFinset := by
  exact fun _ h ↦ List.mem_toFinset.mpr
    ((hp.trans (List.mem_sublists.mp ho)).subset (List.mem_toFinset.mp h))

omit [Fact (2 < L)] in
theorem cbOrder_prior (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (prior : List Pt) (hp : prior.Sublist order) :
    prior.toFinset.image (starTorusChart x turns) ⊆ (cbOrderInputs c x i turns ha order ho).val := by
  rw [← cbOrder_image]
  exact fun _ h ↦ List.mem_toFinset.mpr ((hp.map _).subset (List.mem_toFinset.mp h))

theorem cbMatrix_correction (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (b : Pt) (hl : order.getLast? = some b) :
    let J := cbOrderInputs c x i turns ha order ho
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    let done := order.dropLast.toFinset.image (starTorusChart x turns)
    (∏ y ∈ done, cbArmBase a y) * (cbArmOmitWeight c a black x done : ℝ) *
      (∑ y ∈ J.val \ done, cbArmExtra a y *
        cbArmWeighted (a.freshNeighbors y) (fun K ↦ (cbArmLowerWeight c x done K : ℝ))) =
        if cbPre outer b < 3 then (cbCorrection outer order b : ℝ) else 0 := by
  intro J a black outer done
  have hd : order.dropLast.Sublist order := List.dropLast_sublist _
  have hs := cbOrder_sub ho hd
  have hb : b ∈ (activeCase i).2 :=
    (List.mem_sublists.mp ho).subset (List.mem_of_getLast? hl)
  have hdiff : J.val \ done = {starTorusChart x turns b} :=
    cbOrder_diff hL c x i turns ha order ho b hl
  have hj := (Finset.mem_sdiff.mp (show starTorusChart x turns b ∈ J.val \ done by
    rw [hdiff]; simp)).1
  have hp := cbBlack_prod hL hEven phase c hw x hx i turns ha J order.dropLast
    (hd.trans (List.mem_sublists.mp ho)) (cbOrder_prior c x i turns ha order ho _ hd)
  have hm := cbTable_omit hL hEven phase c hw x hx i turns ha J order.dropLast hs
  have hf := cbChild_fresh hL c x i turns ha J b hb order.dropLast hs
  have he := (cbBlack_rates hL hEven phase c hw x hx i turns ha J b hb hj).2.1
  rw [hdiff, Finset.sum_singleton]
  dsimp only [done, a, black, outer] at *
  rw [hp, hm, hf, he]
  split
  · rename_i ht
    rw [cbCorrection, cbBase_div _ _ _ hl ht]
    push_cast
    ring
  · rw [zero_mul, mul_zero]

theorem cbMatrix_eq (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists) :
    let J := cbOrderInputs c x i turns ha order ho
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    cbArmLocalMatrix c (checkerboardSevenBlack hEven phase) x J
      (cbListPick (order.map (starTorusChart x turns))) =
        (cbLayoutMatrixRaw outer (decide (spectators c x = ∅)) order : ℝ) := by
  intro J outer
  have hs := cbOrder_sub ho (List.Sublist.refl _)
  have he : J.val = order.toFinset.image (starTorusChart x turns) := cbOrder_image _ _
  have hp := cbBlack_prod hL hEven phase c hw x hx i turns ha J order
    (List.mem_sublists.mp ho) he.ge
  have hm := cbTable_matrix hL hEven phase c hw x hx i turns ha J order hs
  have hu := cbTable_omit hL hEven phase c hw x hx i turns ha J order hs
  rw [← he] at hp hm hu
  have hl := cbOrder_last hL c x i turns ha order ho
  dsimp only [cbArmLocalMatrix, cbLayoutMatrixRaw, J, outer] at *
  rw [hp, hm, hl, hu]
  simp only [decide_eq_true_eq]
  split
  · cases hg : order.getLast? with
    | none =>
      have hz := List.getLast?_eq_none_iff.mp hg
      have hj : (cbOrderInputs c x i turns ha order ho).val = ∅ := by rw [he, hz]; simp
      have hem : (cbOrderInputs c x i turns ha order ho).val \
          order.dropLast.toFinset.image (starTorusChart x turns) = ∅ := by rw [hj, Finset.empty_sdiff]
      simp [hem, cbTrimMatrix, cbFullMatrix]
    | some b =>
      have hc := cbMatrix_correction hL hEven phase c hw x hx i turns ha order ho b hg
      dsimp only at hc
      rw [hc]
      dsimp only
      split <;> simp [cbTrimMatrix, cbFullMatrix]
  · simp [cbFullMatrix]

theorem cbMatrix_costs (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2) :
    cbMatrixCosts (checkerboardSevenBlack hEven phase) := by
  intro c hw _ x hx i turns _ ha order ho
  exact (cbMatrix_eq hL hEven phase c hw x hx i turns ha order ho).le

end PEPSProofs.ReadoutBorn
