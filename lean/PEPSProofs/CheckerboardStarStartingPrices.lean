import PEPSProofs.CheckerboardStarStop
import PEPSProofs.CheckerboardStarTorusColor
import PEPSProofs.CheckerboardStarTorusChild

/-! The starting depths of the `D = 6`, `p = 2` distance induction in
`fd:sec:checkersixstars`. The comparison uses the actual profiles on the
cut, including any separately traced legs from previous deletions. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

/-- A common scale for the general and star charges at every starting depth. -/
noncomputable def checkerboardStartingScale (d : ℕ) : ℝ :=
  512 * (99999 / 100000 : ℝ) ^ d

theorem checkerboardStartingScale_pos (d : ℕ) : 0 < checkerboardStartingScale d := by
  unfold checkerboardStartingScale
  exact mul_pos (by norm_num) (pow_pos (by norm_num) _)

private theorem checkerboardStartingScale_ge {d : ℕ} (hd : d ≤ 10) :
    (256 : ℝ) ≤ checkerboardStartingScale d := by
  have h : (1 / 2 : ℝ) ≤ (99999 / 100000 : ℝ) ^ d := by
    exact (show (1 / 2 : ℝ) ≤ (99999 / 100000 : ℝ) ^ (10 : ℕ) by norm_num).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)
  unfold checkerboardStartingScale
  linarith

private theorem startingHaar_table : ∀ (i t : Fin 4), i.val + 1 + t.val ≤ 4 →
    haar false (i.val + 1) t.val ≤ weight false (i.val + 1) t.val ∧
      ∀ b, haar b (i.val + 1) t.val ≤ 1 := by
  decide +kernel

private theorem startingBlackHaar_table : ∀ t : Fin 4,
    haar true 1 t.val ≤ 2 * weight true 1 t.val := by
  decide +kernel

private theorem startingMixedFactor_table : ∀ b : Fin 4, 1 ≤ mixedFactor b.val := by
  decide +kernel

private theorem startingStarPrice_table : ∀ b : Bool, ∀ s : Fin 4,
    (1 / 64 : ℚ) ≤ starPrice b s := by
  decide +kernel

section Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The endpoint Haar starting estimate, with each selected vertex counted once. -/
noncomputable def startingHaarBound (c : Cut G) (black : V → Bool) : ℝ :=
  4 * ∏ y ∈ c.selected.image Prod.fst, (endpointHaar c black y : ℝ)

private theorem startingProfile_index (c : Cut G) (hDegree : ∀ y, G.degree y ≤ 4)
    {y : V} (hy : y ∈ c.selected.image Prod.fst) :
    ∃ i t : Fin 4, (c.profile y).1 = i.val + 1 ∧ (c.profile y).2 = t.val ∧
      i.val + 1 + t.val ≤ 4 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  have hSelected : 0 < (c.profile e.1).1 :=
    Finset.card_pos.mpr ⟨e.2, Cut.mem_selectedAt.mpr he⟩
  have hSum := c.profile_fresh_sum e.1
  have hBound := hDegree e.1
  let i : Fin 4 := ⟨(c.profile e.1).1 - 1, by omega⟩
  let t : Fin 4 := ⟨(c.profile e.1).2, by omega⟩
  exact ⟨i, t, by dsimp [i]; omega, rfl, by dsimp [i, t]; omega⟩

private theorem startingHaar_le_endpointWeight (c : Cut G) (black : V → Bool)
    (hDegree : ∀ y, G.degree y ≤ 4) (hStar : c.BlackStar black)
    {y : V} (hy : y ∈ c.selected.image Prod.fst) :
    endpointHaar c black y ≤ (if black y then 2 else 1) *
      weight (black y) (c.profile y).1 (c.profile y).2 := by
  obtain ⟨i, t, hSelected, hTraced, hTotal⟩ := startingProfile_index c hDegree hy
  by_cases hBlack : black y = true
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have hAt := c.blackStar_selectedAt_singleton black hStar
      (Cut.mem_blackSelected.mpr ⟨he, hBlack⟩)
    have hOne : (c.profile e.1).1 = 1 := by simp [Cut.profile, hAt]
    simpa only [endpointHaar, hBlack, hOne, hTraced, ite_true] using startingBlackHaar_table t
  · have hWhite : black y = false := Bool.eq_false_of_not_eq_true hBlack
    simpa only [endpointHaar, hWhite, hSelected, hTraced, Bool.false_eq_true, ite_false,
      one_mul] using (startingHaar_table i t hTotal).1

private theorem startingHaar_prod_le_general (c : Cut G) (black : V → Bool)
    (hDegree : ∀ y, G.degree y ≤ 4) (hStar : c.BlackStar black) (hNe : c.selected.Nonempty) :
    (∏ y ∈ c.selected.image Prod.fst, endpointHaar c black y) ≤ 8 * generalStopPrice c black := by
  let factor (y : V) : ℚ := if black y then 2 else 1
  let w (y : V) : ℚ := weight (black y) (c.profile y).1 (c.profile y).2
  have hFactor : (∏ y ∈ c.selected.image Prod.fst, factor y) =
      (2 : ℚ) ^ (c.blackSelected black).card := by
    rw [show (∏ y ∈ c.selected.image Prod.fst, factor y) =
      ∏ _ ∈ (c.selected.image Prod.fst).filter (fun y ↦ black y = true), (2 : ℚ) from
        (Finset.prod_filter (fun y ↦ black y = true) (fun _ ↦ (2 : ℚ))).symm,
      Finset.prod_const, blackSelected_card_eq_endpoints c black hStar]
  have hWeights : (∏ y ∈ c.selected.image Prod.fst, w y) = (cutWeightPrices c black).prod :=
    Finset.prod_eq_multiset_prod _ _
  have hProductNonneg := Multiset.prod_nonneg (cutWeightPrices_nonneg c black)
  have hFactorBound : (2 : ℚ) ^ (c.blackSelected black).card ≤ 8 * mixedFactor (c.blackSelected black).card := by
    have hMixed := startingMixedFactor_table ⟨(c.blackSelected black).card, by have := hStar.1; omega⟩
    change 1 ≤ mixedFactor (c.blackSelected black).card at hMixed
    calc
      _ ≤ (2 : ℚ) ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) hStar.1
      _ ≤ _ := by linarith
  calc
    _ ≤ ∏ y ∈ c.selected.image Prod.fst, factor y * w y :=
      Finset.prod_le_prod₀ (fun y _ ↦ endpointHaar_nonneg c black y)
        (fun _ hy ↦ startingHaar_le_endpointWeight c black hDegree hStar hy)
    _ = (2 : ℚ) ^ (c.blackSelected black).card * (cutWeightPrices c black).prod := by
      rw [Finset.prod_mul_distrib, hFactor, hWeights]
    _ ≤ _ := by
      rw [generalStopPrice, ite_eq_right hNe.ne_empty, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hFactorBound hProductNonneg

/-- A nonempty general frontier pays its stopping charge at every starting
depth. Only the at most three black endpoints can cost more than their weights. -/
theorem startingHaar_div_le_generalStopPrice (c : Cut G) (black : V → Bool)
    (hDegree : ∀ y, G.degree y ≤ 4) (hStar : c.BlackStar black) (hNe : c.selected.Nonempty)
    {d : ℕ} (hd : d ≤ 10) :
    startingHaarBound c black / checkerboardStartingScale d ≤ (generalStopPrice c black : ℝ) := by
  have hProduct : (∏ y ∈ c.selected.image Prod.fst, (endpointHaar c black y : ℝ)) ≤
      8 * (generalStopPrice c black : ℝ) := by
    exact_mod_cast startingHaar_prod_le_general c black hDegree hStar hNe
  have hNonneg : 0 ≤ (generalStopPrice c black : ℝ) := by
    have h := Finset.prod_nonneg (s := c.selected.image Prod.fst)
      (fun y _ ↦ show 0 ≤ (endpointHaar c black y : ℝ) by exact_mod_cast endpointHaar_nonneg c black y)
    linarith
  rw [div_le_iff₀ (checkerboardStartingScale_pos d), startingHaarBound]
  calc
    _ ≤ 32 * (generalStopPrice c black : ℝ) := by linarith
    _ ≤ (checkerboardStartingScale d) * (generalStopPrice c black : ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (32 : ℝ) ≤ 256).trans
        (checkerboardStartingScale_ge hd)) hNonneg
    _ = _ := mul_comm _ _

/-- All eight star charges pay the starting estimate. Additional traced
legs at the actual endpoints are covered by the same profile table. -/
theorem startingHaar_div_le_starPrice (c : Cut G) (black : V → Bool)
    (hDegree : ∀ y, G.degree y ≤ 4) (receiverBlack : Bool) (shape : Fin 4)
    {d : ℕ} (hd : d ≤ 10) :
    startingHaarBound c black / checkerboardStartingScale d ≤ (starPrice receiverBlack shape : ℝ) := by
  have hProduct : (∏ y ∈ c.selected.image Prod.fst, (endpointHaar c black y : ℝ)) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun y _ ↦ by exact_mod_cast endpointHaar_nonneg c black y)
    intro y hy
    obtain ⟨i, t, hSelected, hTraced, hTotal⟩ := startingProfile_index c hDegree hy
    rw [endpointHaar, hSelected, hTraced]
    exact_mod_cast (startingHaar_table i t hTotal).2 (black y)
  have hPrice : (1 / 64 : ℝ) ≤ (starPrice receiverBlack shape : ℝ) := by
    have hCast : ((1 / 64 : ℚ) : ℝ) ≤ (starPrice receiverBlack shape : ℝ) := by
      exact_mod_cast startingStarPrice_table receiverBlack shape
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hCast
  rw [div_le_iff₀ (checkerboardStartingScale_pos d), startingHaarBound]
  calc
    _ ≤ 4 := by linarith
    _ = (1 / 64 : ℝ) * 256 := by norm_num
    _ ≤ _ := mul_le_mul hPrice (checkerboardStartingScale_ge hd) (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 1 / 64).trans hPrice)

end Cut

open TNLean.PEPS (TorusVertex torusGraph)

/-- The two starting hypotheses of the paired distance induction on the
actual torus cuts. The analytic input is the endpoint Haar estimate under
the true-prefix score, together with the zero error of the empty selection. -/
theorem starTorus_normalizedStartingPrices {L : ℕ} [NeZero L] [Fact (1 < L)]
    [DecidableRel (torusGraph L L).Adj] [LinearOrder (TorusVertex L L)]
    (hL : 3 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (error : ℕ → Cut (torusGraph L L) → ℝ)
    (hZero : ∀ d ≤ 10, ∀ c, c.selected = ∅ → error d c ≤ 0)
    (hHaar : ∀ d ≤ 10, ∀ c, c.selected.Nonempty →
      error d c ≤ startingHaarBound c (checkerboardSevenBlack hEven phase)) :
    (∀ d ≤ 10, ∀ c, c.BlackStar (checkerboardSevenBlack hEven phase) →
      error d c / checkerboardStartingScale d ≤ (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ)) ∧
    (∀ d ≤ 10, ∀ c (z : TorusVertex L L) (shape turns : Fin 4),
      c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      error d c / checkerboardStartingScale d ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) := by
  have hDegree (y : TorusVertex L L) : (torusGraph L L).degree y ≤ 4 := by
    change ((torusGraph L L).neighborFinset y).card ≤ 4
    rw [starTorus_neighborFinset hL y]
    exact Finset.card_image_le.trans (by simp)
  refine ⟨?_, ?_⟩
  · intro d hd c hStar
    by_cases hEmpty : c.selected = ∅
    · rw [generalStopPrice, ite_eq_left hEmpty, Rat.cast_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hZero d hd c hEmpty) (checkerboardStartingScale_pos d).le
    · have hNe := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hPrice := startingHaar_div_le_generalStopPrice c _ hDegree hStar hNe hd
      have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
          TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
      rw [hDec] at hPrice
      exact (div_le_div_of_nonneg_right (hHaar d hd c hNe) (checkerboardStartingScale_pos d).le).trans hPrice
  · intro d hd c z shape turns hSelected
    have hArity : ∀ s : Fin 4, 0 < starArity s := by decide +kernel
    have hNe : c.selected.Nonempty := by
      rw [hSelected]
      apply Finset.Nonempty.image
      exact Finset.card_pos.mp ((starRepresentativeEdges_card shape).symm ▸ hArity shape)
    exact (div_le_div_of_nonneg_right (hHaar d hd c hNe) (checkerboardStartingScale_pos d).le).trans
      (startingHaar_div_le_starPrice c _ hDegree (!(checkerboardSevenBlack hEven phase z)) shape hd)

end PEPSProofs.ReadoutBorn.CheckerboardStar
