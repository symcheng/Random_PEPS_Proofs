import PEPSProofs.CheckerboardLayoutBlack

/-! Use the certificate’s nonempty child sublists to compute the torus sums. -/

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

attribute [local instance] cbArmAdjacentDec

def cbChildPoints (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (b : Pt) :=
  (cbTableLive c x i turns).filter fun p ↦ decide (coordinateAdjacent b p)

omit [Fact (2 < L)] in
theorem cbChild_list (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (b : Pt) (hb : b ∈ (activeCase i).2) :
    cbChildren (cbTableSites i (whiteGeneration_actual_flags c x i turns)) b =
      (cbChildPoints c x i turns b).map (cbTableLabel c x i turns) := by
  rw [cbChildren, cbTable_active, List.filter_map, cbChildPoints]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp [cbTableLabel, cbTable_incident, hb]

omit [Fact (2 < L)] in
theorem cbChild_points (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (b : Pt) :
    (cbChildPoints c x i turns b).Nodup ∧
      (cbChildPoints c x i turns b).toFinset = cbArmChildren c x i turns b := by
  obtain ⟨hn, he⟩ := cbTable_live c x i turns
  refine ⟨hn.filter _, ?_⟩
  rw [cbArmChildren, ← he]
  ext p
  simp [cbChildPoints]

theorem cbChild_nonempty_sum {α : Type*} (xs : List (List α)) (f : List α → ℚ) :
    ((xs.filter fun ys ↦ !ys.isEmpty).map f).sum =
      (xs.map fun ys ↦ if ys.isEmpty then 0 else f ys).sum := by
  induction xs with
  | nil => rfl
  | cons ys xs ih =>
    cases ys <;> simp [ih]

theorem cbChild_sum {α β : Type*} [DecidableEq α] (xs : List α) (hn : xs.Nodup) (label : α → β)
    (f : Finset α → ℝ) (g : List β → ℚ)
    (h : ∀ ys ∈ xs.sublists, ys ≠ [] → f ys.toFinset = (g (ys.map label) : ℝ)) :
    let sites := xs.map label
    ∑ K ∈ xs.toFinset.powerset.erase ∅, f K / (6 : ℝ) ^ (xs.toFinset.card - K.card) =
      (((sites.sublists.filter fun zs ↦ !zs.isEmpty).map fun zs ↦
        Layout.weight sites.length zs.length * g zs).sum : ℚ) := by
  dsimp only
  let F (K : Finset α) : ℝ :=
    if K = ∅ then 0 else f K / (6 : ℝ) ^ (xs.toFinset.card - K.card)
  trans ∑ K ∈ xs.toFinset.powerset.erase ∅, F K
  · exact Finset.sum_congr rfl fun K hK ↦ (ite_eq_right (Finset.mem_erase.mp hK).1).symm
  rw [cbChild_nonempty_sum, List.sublists_map, List.map_map]
  refine cbTable_subset_sum hn F _ (by simp [F]) ?_
  intro ys hy
  have hlen := List.toFinset_card_of_nodup (hn.sublist (List.mem_sublists.mp hy))
  by_cases he : ys = []
  · simp [he, F]
  have hne : ys.toFinset ≠ ∅ := by simpa using he
  have hweight (n k : ℕ) : Layout.weight n k = 1 / (6 : ℚ) ^ (n-k) := rfl
  simp only [F, ite_eq_right hne, h ys hy he, Function.comp_apply, List.isEmpty_iff,
    List.map_eq_nil_iff, ite_eq_right he, List.length_map, List.toFinset_card_of_nodup hn,
    hlen, hweight, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  ring

def cbChildWeighted (sites : List Layout.Site) (g : List Layout.Site → ℚ) : ℚ :=
  ((sites.sublists.filter fun zs ↦ !zs.isEmpty).map fun zs ↦
    Layout.weight sites.length zs.length * g zs).sum

omit [Fact (2 < L)] in
theorem cbChild_weighted (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (b : Pt) (hb : b ∈ (activeCase i).2)
    (f : Finset TV → ℝ) (g : List Layout.Site → ℚ)
    (h : ∀ ys ∈ (cbChildPoints c x i turns b).sublists, ys ≠ [] →
      f (ys.toFinset.image (starTorusChart x turns)) = (g (ys.map (cbTableLabel c x i turns)) : ℝ)) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    cbArmWeighted (a.freshNeighbors (starTorusChart x turns b)) f =
      (cbChildWeighted (cbChildren (cbTableSites i (whiteGeneration_actual_flags c x i turns)) b) g : ℝ) := by
  intro a
  obtain ⟨hn, he⟩ := cbChild_points c x i turns b
  rw [cbArm_chart_child_sum hL c x i turns ha J b hb, ← he, cbChild_list c x i turns b hb]
  exact cbChild_sum _ hn _ (fun K ↦ f (K.image (starTorusChart x turns))) g h

omit [Fact (2 < L)] in
theorem cbChild_active (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (b : Pt)
    (ys : List Pt) (hy : ys ∈ (cbChildPoints c x i turns b).sublists) :
    ys.Nodup ∧ ys.toFinset ⊆ cbArmActive c x i turns := by
  obtain ⟨hn, he⟩ := cbChild_points c x i turns b
  have hs := List.mem_sublists.mp hy
  refine ⟨hn.sublist hs, fun p hp ↦ ?_⟩
  have hm : p ∈ (cbChildPoints c x i turns b).toFinset :=
    List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hp))
  rw [he] at hm
  exact (Finset.mem_filter.mp hm).1

omit [Fact (2 < L)] in
theorem cbChild_lower (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset)
    (b : Pt) (ys : List Pt) (hy : ys ∈ (cbChildPoints c x i turns b).sublists) :
    cbArmLowerWeight c x (prior.toFinset.image (starTorusChart x turns))
      (ys.toFinset.image (starTorusChart x turns)) =
      cbLower (ys.map (cbTableLabel c x i turns)) prior := by
  obtain ⟨hn, hs⟩ := cbChild_active c x i turns b ys hy
  rw [cbArm_chart_lower hL c x i turns ha prior.toFinset hprior ys.toFinset hs,
    cbLower, List.map_map, ← List.prod_toFinset _ hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨_, ho, _, hd⟩ := cbTable_factors c x i turns prior hprior p (hs hp)
  rw [← ho, ← hd]
  rfl

omit [Fact (2 < L)] in
theorem cbChild_fresh (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (b : Pt) (hb : b ∈ (activeCase i).2)
    (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    cbArmWeighted (a.freshNeighbors (starTorusChart x turns b))
      (fun K ↦ (cbArmLowerWeight c x (prior.toFinset.image (starTorusChart x turns)) K : ℝ)) =
        (cbFresh (cbTableSites i (whiteGeneration_actual_flags c x i turns)) b prior : ℝ) := by
  intro a
  apply cbChild_weighted hL c x i turns ha J b hb _ (fun zs ↦ cbLower zs prior)
  intro ys hy _
  exact congrArg Rat.cast (cbChild_lower hL c x i turns ha prior hprior b ys hy)

end PEPSProofs.ReadoutBorn
