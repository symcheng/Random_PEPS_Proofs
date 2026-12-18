import PEPSProofs.CheckerboardLayoutPrice
import PEPSProofs.CheckerboardArmChart
import PEPSProofs.CheckerboardWhiteGenerationActualSmallRows

/-! Read both table formats as the same evaluated forest, with the actual flags. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


def cbTableSites (i : Fin 8) (flags : List ℕ) :=
  ((generationOuterPositions i).zip flags).map fun (p, f) ↦ Layout.label (activeCase i).2 p f

theorem cbTable_zip (xs : List (ℤ × ℤ)) : xs.zip (List.range xs.length) = xs.zipIdx := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

def cbTableBits (n mask : ℕ) :=
  (List.range n).map fun j ↦ if mask.testBit j then 2 else 0

theorem cbTable_bits_zero (n mask : ℕ) : (cbTableBits n mask).count 1 = 0 := by
  rw [List.count_eq_zero]
  intro h
  obtain ⟨j, _, hj⟩ := List.mem_map.mp h
  split at hj <;> contradiction

theorem cbTable_isolated (i : Fin 8) (mask : ℕ) :
    let flags := cbTableBits (generationOuterPositions i).length mask
    generationIsolatedPrice i mask = (do
      let data ← Layout.runForest (activeCase i).2 (cbTableSites i flags) true
      return Layout.totalPrice (activeCase i).1.1 (activeCase i).1.2
        (activeCase i).2.length data 0 (flags.count 1)) := by
  simp only [cbTable_bits_zero]
  simp only [cbTableSites, cbTableBits, List.zip_map_right, cbTable_zip, List.map_map]
  rfl

def cbTableEval (i : Fin 8) (old : ℕ) (flags : List ℕ) : Option ℕ := do
  let data ← Layout.runForest (activeCase i).2 (cbTableSites i flags) (decide (old = 0))
  return Layout.totalPrice (activeCase i).1.1 (activeCase i).1.2 (activeCase i).2.length
    data old (flags.count 1)

theorem cbTable_eval (i : Fin 8) (old : ℕ) (flags : List ℕ) (cost : ℕ)
    (hp : generationCutPrice i old flags cost) : cbTableEval i old flags = some cost := by
  by_cases hz : old = 0
  · subst old
    rw [generationCutPrice, ite_eq_left rfl] at hp
    obtain ⟨mask, _, rfl, h⟩ := hp
    rw [cbTable_isolated] at h
    exact h
  · rw [generationCutPrice, ite_eq_right hz] at hp
    simp only [cbTableEval, hz, decide_false]
    exact hp

theorem cbTable_extract (i : Fin 8) (old : ℕ) (flags : List ℕ) (cost : ℕ)
    (hp : generationCutPrice i old flags cost) :
    ∃ data, Layout.runForest (activeCase i).2 (cbTableSites i flags) (decide (old = 0)) = some data ∧
      Layout.totalPrice (activeCase i).1.1 (activeCase i).1.2 (activeCase i).2.length
        data old (flags.count 1) = cost := by
  have he := cbTable_eval i old flags cost hp
  unfold cbTableEval at he
  cases h : Layout.runForest (activeCase i).2 (cbTableSites i flags) (decide (old = 0)) with
  | none => rw [h] at he; contradiction
  | some data =>
    rw [h] at he
    exact ⟨data, rfl, Option.some.inj he⟩

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbTable_arm_inj (hL : 5 ≤ L) (x : TV) (i : Fin 8) (turns : Fin 4) :
    Set.InjOn (starTorusChart x turns) (↑(activeCase i).2.toFinset) := by
  intro p hp q hq
  obtain ⟨j, rfl⟩ := activeCase_arm_spoke i (List.mem_toFinset.mp hp)
  obtain ⟨k, rfl⟩ := activeCase_arm_spoke i (List.mem_toFinset.mp hq)
  exact starTorusChart_injOn (r := 1) (by omega) x turns
    (starSpoke_inOffsetBox j) (starSpoke_inOffsetBox k)

omit [Fact (2 < L)] in
theorem cbTable_arm_count (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns)) :
    (c.freshNeighbors x).card = (activeCase i).2.length := by
  have h : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  rw [ha, Finset.card_image_of_injOn (cbTable_arm_inj hL x i turns), List.toFinset_card_of_nodup h]

/-- What remains before numerical rounding. The only output to identify
is the unscaled forest of retained subsets and its black source sum. -/
def cbTableComparison (black : TV → Bool) : Prop :=
  ∀ (c : Cut (TG)), c.blackSelected black = ∅ →
    (∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) →
    ∀ x ∈ c.selected.image Prod.fst, ∀ (i : Fin 8) (turns : Fin 4),
      (activeCase i).1 = c.profile x →
      c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns) →
      let flags := whiteGeneration_actual_flags c x i turns
      ∀ data, Layout.runForest (activeCase i).2 (cbTableSites i flags)
        (decide (spectators c x = ∅)) = some data →
        cbLayoutForest c black x (flags.count 1) data

theorem cbTable_bound (hL : 5 ≤ L) (black : TV → Bool) (h : cbTableComparison black)
    (c : Cut (TG)) (hw : c.blackSelected black = ∅)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (x : TV) (hx : x ∈ c.selected.image Prod.fst) (i : Fin 8) (turns : Fin 4) (cost : ℕ)
    (hp : (activeCase i).1 = c.profile x)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (hc : generationCutPrice i ((c.selected.image Prod.fst).card - 1)
      (whiteGeneration_actual_flags c x i turns) cost) :
    ∃ pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r,
      cbRootLayoutPrice c black x pick ≤ (cost : ℝ) / 10 ^ 13 := by
  obtain ⟨data, hrun, hprice⟩ := cbTable_extract _ _ _ _ hc
  have he : spectators c x = ∅ ↔ (c.selected.image Prod.fst).card - 1 = 0 := by
    rw [← Finset.card_eq_zero, spectators, Finset.card_erase_of_mem hx]
  rw [← decide_eq_decide.mpr he] at hrun
  have hf' := h c hw hf x hx i turns hp ha data hrun
  obtain ⟨pick, bound⟩ := cbCell_forest c black x hx (hf x hx) _ _ hf'
  rw [← hp, cbTable_arm_count hL c x i turns ha, hprice, cbCell] at bound
  refine ⟨pick, ?_⟩
  simpa only [show Layout.unit = 10 ^ 13 from rfl, Nat.cast_pow, Nat.cast_ofNat] using bound

end PEPSProofs.ReadoutBorn
