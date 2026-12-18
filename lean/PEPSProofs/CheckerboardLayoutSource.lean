import PEPSProofs.CheckerboardLayoutTable

/-! Realize the evaluator's source sum on the retained torus subsets. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


theorem cbTable_sublists {α : Type*} [DecidableEq α] (xs : List α) :
    xs.sublists.toFinset.image List.toFinset = xs.toFinset.powerset := by
  ext K
  rw [Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨ys, h, rfl⟩
    exact fun _ hx ↦ List.mem_toFinset.mpr ((List.mem_sublists.mp
      (List.mem_toFinset.mp h)).subset (List.mem_toFinset.mp hx))
  · intro h
    refine ⟨xs.filter (fun x ↦ decide (x ∈ K)), List.mem_toFinset.mpr
      (List.mem_sublists.mpr List.filter_sublist), ?_⟩
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp fun hx ↦ List.mem_toFinset.mp (h hx)

theorem cbTable_subset_inj {α : Type*} [DecidableEq α] {xs : List α} (hn : xs.Nodup) :
    Set.InjOn (fun ys : List α ↦ ys.toFinset) (↑xs.sublists.toFinset) := by
  apply Finset.injOn_of_card_image_eq
  rw [cbTable_sublists, Finset.card_powerset, List.toFinset_card_of_nodup hn,
    List.toFinset_card_of_nodup hn.sublists, List.length_sublists]

theorem cbTable_subset_sum {α : Type*} [DecidableEq α] {xs : List α} (hn : xs.Nodup)
    (f : Finset α → ℝ) (g : List α → ℚ) (hzero : f ∅ = 0)
    (h : ∀ ys ∈ xs.sublists, f ys.toFinset = (g ys : ℝ)) :
    ∑ K ∈ xs.toFinset.powerset.erase ∅, f K = ((xs.sublists.map g).sum : ℚ) := by
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _), hzero, sub_zero,
    ← cbTable_sublists, Finset.sum_image (cbTable_subset_inj hn), Rat.cast_list_sum,
    List.map_map, ← List.sum_toFinset _ hn.sublists]
  exact Finset.sum_congr rfl (fun ys hy ↦ h ys (List.mem_toFinset.mp hy))

def cbTableStar (receiver : Bool) (b : ℤ × ℤ) (xs : List (ℤ × ℤ)) : Prop :=
  ∃ s r : Fin 4, xs.toFinset =
    (starRepresentative s).image (fun j ↦ b + starSpoke (r + j)) ∧
    Layout.sourcePrice receiver b xs = starPrice receiver s

instance cbTableStarDec (receiver : Bool) (b : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    Decidable (cbTableStar receiver b xs) := by unfold cbTableStar; infer_instance

set_option maxHeartbeats 1200000 in
theorem cbTable_black_star (i : Fin 8) (xs : List (ℤ × ℤ))
    (hm : xs ∈ (activeCase i).2.sublists) (hn : xs ≠ []) :
    cbTableStar true 0 xs := by
  have h : ((activeCase i).2.sublists.all fun ys ↦
      decide (ys ≠ [] → cbTableStar true 0 ys)) = true := by
    fin_cases i <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h xs hm) hn

omit [NeZero L] [Fact (1 < L)] in
theorem cbTable_source_star (x : TV) (turns : Fin 4) (receiver : Bool)
    (b : ℤ × ℤ) (xs : List (ℤ × ℤ)) (hn : xs ≠ []) (h : cbTableStar receiver b xs) :
    cbArmSource receiver (starTorusChart x turns b)
      (xs.toFinset.image (starTorusChart x turns)) = (Layout.sourcePrice receiver b xs : ℝ) := by
  obtain ⟨s, r, he, hp⟩ := h
  have hne : xs.toFinset.image (starTorusChart x turns) ≠ ∅ := by simpa using hn
  rw [hp]
  refine cbArm_source_chart receiver _ _ hne s (turns + r) ?_
  rw [he, Finset.image_image]
  refine Finset.image_congr fun j _ ↦ ?_
  rw [Function.comp_apply, starTorusChart_add, starQuarterTurn_spoke, ← add_assoc]
  exact congrArg (torusOffset (starTorusChart x turns b)) (starQuarterTurn_spoke _ _).symm

omit [NeZero L] [Fact (1 < L)] in
theorem cbTable_black (x : TV) (turns : Fin 4) (i : Fin 8) (xs : List (ℤ × ℤ))
    (hm : xs ∈ (activeCase i).2.sublists) :
    cbArmSource true x (xs.toFinset.image (starTorusChart x turns)) =
      (Layout.sourcePrice true 0 xs : ℝ) := by
  by_cases hn : xs = []
  · subst xs
    have he : Layout.sourcePrice true 0 [] = 0 := by decide +kernel
    simp [he, cbArmSource]
  · simpa only [starTorusChart_zero] using
      cbTable_source_star x turns true 0 xs hn (cbTable_black_star i xs hm hn)

def cbTableBlack (arms : List (ℤ × ℤ)) : ℚ :=
  (arms.sublists.map fun xs ↦
    Layout.weight arms.length xs.length * Layout.sourcePrice true 0 xs).sum

theorem cbTable_black_sum (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns)) :
    cbArmWeighted (c.freshNeighbors x) (cbArmSource true x) = (cbTableBlack (activeCase i).2 : ℝ) := by
  have hn : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  rw [cbArm_chart_root_sum hL c x i turns ha, cbTableBlack]
  refine cbTable_subset_sum hn _ _ ?_ ?_
  · simp [cbArmSource]
  · intro ys hy
    have hn' := hn.sublist (List.mem_sublists.mp hy)
    rw [List.toFinset_card_of_nodup hn, List.toFinset_card_of_nodup hn',
      cbTable_black x turns i ys hy, Rat.cast_mul]
    have hw (n k : ℕ) : (Layout.weight n k : ℝ) = 1 / 6 ^ (n - k) := by
      change ((1 / (6 : ℚ) ^ (n - k) : ℚ) : ℝ) = _
      push_cast
      rfl
    rw [hw, mul_comm, ← div_eq_mul_one_div]

def cbTableActive (outer : List Layout.Site) :=
  outer.filter fun v ↦ Layout.state v != 2

def cbTableOld (outer : List Layout.Site) : ℚ :=
  ((cbTableActive outer).map fun v ↦ Layout.scalarFactorAt v []).prod

theorem cbTable_output_of_bind {α : Type*} (m : Option α) (z : ℚ) (data : α × ℚ)
    (h : (do let xs ← m; pure (xs, z)) = some data) : data.2 = z := by
  cases m with
  | none => contradiction
  | some xs =>
    have he : (xs, z) = data := Option.some.inj h
    rw [← he]

theorem cbTable_source_output (arms : List (ℤ × ℤ)) (outer : List Layout.Site) (empty : Bool)
    (data : List Layout.Branch × ℚ) (h : Layout.runForest arms outer empty = some data) :
    data.2 = cbTableBlack arms * cbTableOld outer := by
  exact cbTable_output_of_bind _ _ data h

end PEPSProofs.ReadoutBorn
