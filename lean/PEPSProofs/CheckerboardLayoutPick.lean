import PEPSProofs.CheckerboardLayoutRow

/-! Turn the chart’s sublist order into a schedule for the continuation tree. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

variable {α : Type*} [DecidableEq α]

/-- Use the number of arms already processed as the index in the chart order.
The fallback only extends the rule to arbitrary nonempty inputs. -/
def cbListPick (xs : List α) (r : Finset α) (hr : r.Nonempty) : ↥r := by
  classical
  exact if h : ∃ b : ↥r, xs[(xs.toFinset \ r).card]? = some b.val then h.choose
    else Classical.choice hr.to_subtype

theorem cbList_mem (xs : List α) (hn : xs.Nodup) (i : ℕ) (hi : i < xs.length) :
    xs[i] ∈ xs.toFinset \ (xs.take i).toFinset := by
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi), ?_⟩
  intro h
  obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp h)
  have := hn.getElem_inj.mp he
  omega

theorem cbListPick_eq (xs : List α) (hn : xs.Nodup) (i : ℕ) (hi : i < xs.length)
    (hr : (xs.toFinset \ (xs.take i).toFinset).Nonempty) :
    (cbListPick xs (xs.toFinset \ (xs.take i).toFinset) hr).val = xs[i] := by
  let r := xs.toFinset \ (xs.take i).toFinset
  have sub : (xs.take i).toFinset ⊆ xs.toFinset := fun _ h ↦
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have hv : xs[(xs.toFinset \ r).card]? = some xs[i] := by
    unfold r
    rw [Finset.sdiff_sdiff_eq_self sub, List.toFinset_card_of_nodup
      (hn.sublist (List.take_sublist i xs)), List.length_take_of_le hi.le, List.getElem?_eq_getElem hi]
  have hk : ∃ b : ↥r, xs[(xs.toFinset \ r).card]? = some b.val :=
    ⟨⟨_, cbList_mem xs hn i hi⟩, hv⟩
  rw [cbListPick, dite_eq_left hk]
  exact Option.some.inj (hk.choose_spec.symm.trans hv)

theorem cbListPick_done (xs : List α) (hn : xs.Nodup) (n : ℕ) :
    ArmContinuation.scheduledDone xs.toFinset (cbListPick xs) n ∅ = (xs.take n).toFinset := by
  have step (k i : ℕ) :
      ArmContinuation.scheduledDone xs.toFinset (cbListPick xs) k (xs.take i).toFinset =
        (xs.take (i+k)).toFinset := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [ArmContinuation.scheduledDone]
      by_cases hi : i < xs.length
      · have hr : (xs.toFinset \ (xs.take i).toFinset).Nonempty := ⟨_, cbList_mem xs hn i hi⟩
        have he : insert xs[i] (xs.take i).toFinset = (xs.take (i+1)).toFinset := by
          rw [List.take_succ_eq_append_getElem hi]
          ext a
          simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append,
            List.mem_singleton, or_comm]
        rw [dite_eq_left hr, cbListPick_eq xs hn i hi hr, he, ih, show i+1+k = i+k.succ by omega]
      · rw [List.take_of_length_le (Nat.le_of_not_gt hi),
          List.take_of_length_le (show xs.length ≤ i + k.succ by omega)]
        simp
  simpa using step n 0

theorem cbListPick_next (xs : List α) (hn : xs.Nodup) (A : Finset α) (ha : A = xs.toFinset)
    (i : ℕ) (hi : i < xs.length) (hr : (A \ ArmContinuation.scheduledDone A
      (cbListPick xs) i ∅).Nonempty) :
    (cbListPick xs (A \ ArmContinuation.scheduledDone A (cbListPick xs) i ∅) hr).val = xs[i] := by
  subst A
  generalize hd : ArmContinuation.scheduledDone xs.toFinset (cbListPick xs) i ∅ = done at hr ⊢
  rw [cbListPick_done xs hn] at hd
  subst done
  exact cbListPick_eq xs hn i hi hr

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


local notation "Pt" => ℤ × ℤ

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbOrder_nodup (hL : 5 ≤ L) (x : TV) (i : Fin 8) (turns : Fin 4)
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists) :
    (order.map (starTorusChart x turns)).Nodup := by
  have hn : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  have hsub := List.mem_sublists.mp ho
  exact (hn.sublist hsub).map_on fun _ hp _ hq ↦ cbTable_arm_inj hL x i turns
    (List.mem_toFinset.mpr (hsub.subset hp)) (List.mem_toFinset.mpr (hsub.subset hq))

theorem cbOrder_image {β : Type*} [DecidableEq β] (f : α → β) (xs : List α) :
    (xs.map f).toFinset = xs.toFinset.image f := by
  ext y
  simp

def cbOrderInputs (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists) : Inputs c x := by
  refine ⟨(order.map (starTorusChart x turns)).toFinset, Finset.mem_powerset.mpr ?_⟩
  rw [ha, cbOrder_image]
  exact Finset.image_mono _ fun _ h ↦ List.mem_toFinset.mpr
    ((List.mem_sublists.mp ho).subset (List.mem_toFinset.mp h))

omit [Fact (2 < L)] in
theorem cbOrder_card (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists) :
    order.length = (cbOrderInputs c x i turns ha order ho).val.card := by
  change _ = (order.map (starTorusChart x turns)).toFinset.card
  rw [List.toFinset_card_of_nodup (cbOrder_nodup hL x i turns order ho), List.length_map]

omit [Fact (2 < L)] in
theorem cbOrder_done (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists) (k : ℕ) :
    ArmContinuation.scheduledDone (cbOrderInputs c x i turns ha order ho).val
      (cbListPick (order.map (starTorusChart x turns))) k ∅ =
      (order.take k).toFinset.image (starTorusChart x turns) := by
  refine (cbListPick_done _ (cbOrder_nodup hL x i turns order ho) k).trans ?_
  rw [← List.map_take, cbOrder_image]

omit [Fact (2 < L)] in
theorem cbOrder_layer (hL : 5 ≤ L) (black : TV → Bool)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (j : Fin (cbOrderInputs c x i turns ha order ho).val.card) (hj : j.val < order.length) :
    cbArmLocalLayer c black x (cbOrderInputs c x i turns ha order ho)
      (cbListPick (order.map (starTorusChart x turns))) j =
    cbArmLocalScalar c black x (cbOrderInputs c x i turns ha order ho)
      ((order.take j.val).toFinset.image (starTorusChart x turns)) (starTorusChart x turns order[j.val]) := by
  have hn := cbOrder_nodup hL x i turns order ho
  have hi : j.val < (order.map (starTorusChart x turns)).length := by simpa using hj
  unfold cbArmLocalLayer
  dsimp only
  rw [cbListPick_next _ hn (cbOrderInputs c x i turns ha order ho).val rfl j.val hi, List.getElem_map,
    cbOrder_done hL c x i turns ha order ho]

omit [Fact (2 < L)] in
theorem cbOrder_last (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists) :
    let J := cbOrderInputs c x i turns ha order ho
    ArmContinuation.scheduledDone J.val (cbListPick (order.map (starTorusChart x turns)))
      (J.val.card - 1) ∅ = order.dropLast.toFinset.image (starTorusChart x turns) := by
  dsimp only
  rw [cbOrder_done hL c x i turns ha order ho, ← cbOrder_card hL c x i turns ha order ho,
    List.dropLast_eq_take]

end PEPSProofs.ReadoutBorn
