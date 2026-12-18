import PEPSProofs.CheckerboardLayoutSites

/-! Index the evaluator's reverse list of branches by the actual retained torus subsets. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


theorem cbTable_index_list {α β ι κ : Type*} (key : α → κ) (val : ι → κ) (Q : ι → β → Prop)
    {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y ↦ ∃ i, val i = key x ∧ Q i y) xs ys) :
    ∃ js : List ι, js.map val = xs.map key ∧ List.Forall₂ Q js ys := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons he _ ih =>
    obtain ⟨i, hi, hq⟩ := he
    obtain ⟨js, hj, hr⟩ := ih
    exact ⟨i :: js, by rw [List.map_cons, List.map_cons, hi, hj], .cons hq hr⟩

theorem cbTable_index_fn {ι β : Type*} (default : β) (Q : ι → β → Prop)
    {js : List ι} {ys : List β} (h : List.Forall₂ Q js ys) (hn : js.Nodup) :
    ∃ row : ι → β, js.map row = ys ∧ ∀ i ∈ js, Q i (row i) := by
  classical
  induction h with
  | nil => exact ⟨fun _ ↦ default, rfl, by simp⟩
  | @cons j y js ys hj _ ih =>
    obtain ⟨hjs, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨row, he, hq⟩ := ih ht
    let r := Function.update row j y
    have hsame (i : ι) (hi : i ∈ js) : r i = row i :=
      Function.update_of_ne (fun (e : i = j) ↦ hjs (e ▸ hi)) _ _
    refine ⟨r, ?_, ?_⟩
    · rw [List.map_cons, show r j = y from Function.update_self .., ← he]
      exact congrArg (List.cons y) (List.map_congr_left hsame)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simpa [r] using hj
      · rw [hsame i hi]
        exact hq i hi

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbTable_keys_nodup (hL : 5 ≤ L) (x : TV) (i : Fin 8) (turns : Fin 4) :
    ((activeCase i).2.sublists.map fun xs ↦
      xs.toFinset.image (starTorusChart x turns)).Nodup := by
  have hn : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  apply hn.sublists.map_on
  intro xs hx ys hy he
  refine cbTable_subset_inj hn (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) ?_
  have hm (zs : List (ℤ × ℤ)) (hz : zs ∈ (activeCase i).2.sublists) :
      zs.toFinset ∈ (activeCase i).2.toFinset.powerset := by
    rw [← cbTable_sublists]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz)
  exact Finset.image_injOn_powerset_of_injOn (cbTable_arm_inj hL x i turns)
    (hm xs hx) (hm ys hy) he

omit [Fact (2 < L)] in
theorem cbTable_keys (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns)) (js : List (Inputs c x))
    (he : js.map Subtype.val = (activeCase i).2.sublists.map fun xs ↦
      xs.toFinset.image (starTorusChart x turns)) :
    js.Nodup ∧ js.toFinset = Finset.univ := by
  have hn : js.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    rw [he]
    exact cbTable_keys_nodup hL x i turns
  refine ⟨hn, Finset.eq_univ_of_card _ ?_⟩
  have hc := congrArg List.length he
  rw [List.length_map, List.length_map, List.length_sublists] at hc
  rw [List.toFinset_card_of_nodup hn, hc, Fintype.card_coe, Finset.card_powerset,
    cbTable_arm_count hL c x i turns ha]

omit [Fact (2 < L)] in
theorem cbTable_index_rows (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (Q : Inputs c x → Layout.Branch → Prop) (rows : List Layout.Branch)
    (h : List.Forall₂ (fun xs row ↦ ∃ J : Inputs c x,
      J.val = xs.toFinset.image (starTorusChart x turns) ∧ Q J row)
      (activeCase i).2.sublists rows.reverse) :
    ∃ row : Inputs c x → Layout.Branch, rows.Perm (Finset.univ.toList.map row) ∧
      ∀ J, Q J (row J) := by
  obtain ⟨js, he, hr⟩ := cbTable_index_list
    (fun xs : List (ℤ × ℤ) ↦ xs.toFinset.image (starTorusChart x turns))
    Subtype.val Q h
  obtain ⟨hn, hu⟩ := cbTable_keys hL c x i turns ha js he
  obtain ⟨row, hrow, hq⟩ := cbTable_index_fn (Layout.branch 0 0 []) Q hr hn
  have hp : js.Perm Finset.univ.toList :=
    List.perm_of_nodup_nodup_toFinset_eq hn (Finset.nodup_toList _) (by rwa [Finset.toList_toFinset])
  refine ⟨row, ?_, fun J ↦ hq J (List.mem_toFinset.mp (by rw [hu]; exact Finset.mem_univ _))⟩
  refine (List.reverse_perm rows).symm.trans ?_
  rw [← hrow]
  exact hp.map row

/-- Per-order comparison in the evaluator's own enumeration. The list of
rows is reversed because the evaluator prepends each completed row. -/
def cbTableOrders (black : TV → Bool) : Prop :=
  ∀ (c : Cut (TG)), c.blackSelected black = ∅ →
    (∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) →
    ∀ x ∈ c.selected.image Prod.fst, ∀ (i : Fin 8) (turns : Fin 4),
      (activeCase i).1 = c.profile x →
      c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns) →
      let flags := whiteGeneration_actual_flags c x i turns
      ∀ data, Layout.runForest (activeCase i).2 (cbTableSites i flags)
        (decide (spectators c x = ∅)) = some data →
        List.Forall₂ (fun xs row ↦ ∃ J : Inputs c x,
          J.val = xs.toFinset.image (starTorusChart x turns) ∧
          ∃ pick : ∀ r : Finset TV, r.Nonempty → ↥r,
            cbTableRaw c black x J pick row (cbLayoutFar c (flags.count 1)))
          (activeCase i).2.sublists data.1.reverse

omit [Fact (2 < L)] in
theorem cbTable_branches (hL : 5 ≤ L) (black : TV → Bool) (h : cbTableOrders black) :
    cbTableBranches black := by
  intro c hw hf x hx i turns hp ha flags data hr
  exact cbTable_index_rows hL c x i turns ha
    (fun J row ↦ ∃ pick : ∀ r : Finset TV, r.Nonempty → ↥r,
      cbTableRaw c black x J pick row (cbLayoutFar c (flags.count 1))) data.1
    (h c hw hf x hx i turns hp ha data hr)

end PEPSProofs.ReadoutBorn
