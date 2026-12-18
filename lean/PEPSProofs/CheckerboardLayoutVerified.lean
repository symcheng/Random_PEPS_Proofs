import PEPSProofs.CheckerboardLayoutRest

/-! Both per-order prices agree with the exact outputs of the certificate before rounding. -/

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

theorem cbLayer_exit (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (j : ℕ) (hj : j < order.length) :
    let J := cbOrderInputs c x i turns ha order ho
    let done := (order.take j).toFinset.image (starTorusChart x turns)
    let y := starTorusChart x turns order[j]
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    let empty := decide (spectators c x = ∅)
    let prior := (order.take j).reverse
    let z := cbExitPair outer empty order order[j] prior
    cbExitMin c a (checkerboardSevenBlack hEven phase) x done y (skipWhiteEmpty c x J.val done y) =
      ((min z.1 z.2 : ℚ) : ℝ) := by
  intro J done y a outer empty prior z
  have hd : prior.toFinset = (order.take j).toFinset := by simp [prior]
  have hs : prior.toFinset ⊆ (activeCase i).2.toFinset := by
    rw [hd]
    exact cbOrder_sub ho (List.take_sublist j order)
  have hb := (List.mem_sublists.mp ho).subset (List.getElem_mem hj)
  have he := cbExit_min hL hEven phase c hw x hx i turns ha J prior hs order[j] hb
    (cbSkip empty order prior)
  rw [hd] at he
  rw [cbSuffix_skip hL c x i turns ha order ho j hj, Rat.cast_min]
  exact he

omit [Fact (2 < L)] in
theorem cbLayer_algebra (c : Cut (TG)) (x : TV) (outer : List Layout.Site)
    (order prior : List Pt) (b : Pt) (localCount : ℕ) (base s : ℚ) (z : ℚ × ℚ)
    (hs : s = if cbPre outer b < 3 then cbLayerCharge outer order b prior base z else 0) :
    let rate : ℝ := if cbPre outer b < 3 then ((Layout.rates true 1 (cbPre outer b)).2 : ℝ) else 0
    let val := ((min z.1 z.2 : ℚ) : ℝ)
    let far := cbLayoutFar c localCount
    (if cbSkip (decide (spectators c x = ∅)) order prior then (base : ℝ) * rate * val
      else (base : ℝ) * rate * ((cbRemaining outer order prior : ℝ) * val) * far) =
        (s : ℝ) * far := by
  intro rate val far
  rw [hs]
  unfold rate val far
  by_cases ht : cbPre outer b < 3
  · rw [ite_eq_left ht, ite_eq_left ht, cbLayerCharge]
    split
    · rename_i hskip
      obtain ⟨hr, hf⟩ := cbSuffix_unit c x outer order prior localCount hskip
      rw [hr, hf]
      push_cast
      ring
    · push_cast
      ring
  · simp [ht]

theorem cbLayer_eq (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (order : List Pt) (ho : order ∈ (activeCase i).2.sublists)
    (j : ℕ) (hj : j < order.length) (s : ℚ) :
    let J := cbOrderInputs c x i turns ha order ho
    let done := (order.take j).toFinset.image (starTorusChart x turns)
    let y := starTorusChart x turns order[j]
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    let empty := decide (spectators c x = ∅)
    let prior := (order.take j).reverse
    cbLayerValue outer empty order order[j] prior (cbBase outer (order.take j)) = some s →
      cbArmLocalScalar c (checkerboardSevenBlack hEven phase) x J done y =
        (s : ℝ) * cbLayoutFar c ((whiteGeneration_actual_flags c x i turns).count 1) := by
  intro J done y outer empty prior hs
  have ht := List.take_sublist j order
  have hb := (List.mem_sublists.mp ho).subset (List.getElem_mem hj)
  have hj' := (Finset.mem_sdiff.mp (cbSuffix_arms hL c x i turns ha order ho j hj).1).1
  have hp := cbBlack_prod hL hEven phase c hw x hx i turns ha J (order.take j)
    (ht.trans (List.mem_sublists.mp ho)) (cbOrder_prior c x i turns ha order ho _ ht)
  have hr := (cbBlack_rates hL hEven phase c hw x hx i turns ha J order[j] hb hj').2.2
  have he := cbLayer_exit hL hEven phase c hw x hx i turns ha order ho j hj
  have hf := cbArm_chart_far hL hEven phase c hw x hx i turns ha J
  have hv := cbSuffix_product hL hEven phase c hw x hx i turns ha order ho j hj
  have hk := cbSuffix_skip hL c x i turns ha order ho j hj
  rw [cbExit_scalar]
  dsimp only [done, y, J] at *
  rw [hp, hr, he, hf, hv, hk]
  exact cbLayer_algebra c x outer order prior order[j] _ _ _ _
    (cbLayer_value _ _ _ _ _ _ _ hs)

theorem cbLayer_costs (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2) :
    cbLayerCosts (checkerboardSevenBlack hEven phase) := by
  intro c hw _ x hx i turns _ ha order ho flags outer empty J j hj s hs
  exact (cbLayer_eq hL hEven phase c hw x hx i turns ha order ho j hj s hs).le

theorem cbTable_orders (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2) :
    cbTableOrders (checkerboardSevenBlack hEven phase) := by
  exact cbOrder_costs hL _ (cbMatrix_costs hL hEven phase) (cbLayer_costs hL hEven phase)

end PEPSProofs.ReadoutBorn
