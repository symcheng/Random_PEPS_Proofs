import PEPSProofs.CheckerboardStarWhiteArmAssignments
import PEPSProofs.CheckerboardWhiteGenerationActualArrival
import PEPSProofs.CheckerboardWhiteGenerationFarFactors

/-! Match the actual arm sums to the normalization and finite maxima
that appear in the white-generation arithmetic certificate. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive

theorem terminalSum_eq_range (g : ℕ → ℕ → ℚ) (s t d : ℕ) :
    terminalSum g s t d =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : ℚ) / (6 : ℚ) ^ (d - j) * g (s + j) (t + (d - j)) := by
  unfold terminalSum
  let f (j : ℕ) := (d.choose j : ℚ) / (6 : ℚ) ^ (d - j) * g (s + j) (t + d - j)
  change ((List.range (d + 1)).map f).sum = _
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjLe := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hTrace : t + d - j = t + (d - j) := by omega
  simp only [f, hTrace]

private theorem terminalSum_div (g : ℕ → ℕ → ℚ) (z : ℚ) (s t d : ℕ) :
    terminalSum (fun a b => g a b / z) s t d = terminalSum g s t d / z := by
  simp only [terminalSum_eq_range, Finset.sum_div, mul_div_assoc]

private theorem terminalSum_mul (g : ℕ → ℕ → ℚ) (z : ℚ) (s t d : ℕ) :
    terminalSum (fun a b => g a b * z) s t d = terminalSum g s t d * z := by
  simp only [terminalSum_eq_range, Finset.sum_mul, mul_assoc]

private theorem terminalSum_nonneg (g : ℕ → ℕ → ℚ) (hg : ∀ a b, 0 ≤ g a b)
    (s t d : ℕ) : 0 ≤ terminalSum g s t d := by
  rw [terminalSum_eq_range]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hg _ _)

theorem white_endpointWeight_nonneg (s t : ℕ) : 0 ≤ endpointWeight false s t := by
  unfold endpointWeight
  split
  · exact zero_le_one
  · refine div_nonneg ?_ (by positivity)
    simp only [Bool.false_eq_true, ite_false, Array.getD_eq_getD_getElem?, Array.getD_getElem?]
    split
    · rename_i hi
      have hEntries : ∀ i : Fin 10, (0 : ℚ) ≤
          (#[7466411, 999720, 152175, 23164, 5831699, 887687, 135122, 5178173, 788209, 4597884] :
            Array ℚ)[i] := by decide +kernel
      exact hEntries ⟨_, hi⟩
    · exact le_rfl

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- Every assignment represented in the finite sums has a physical
history, and the full matrix continuation reaches a white-only cut. -/
theorem exists_realized_whiteArm_prefixes (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (done : Finset X) (hDone : done ⊆ J) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    (∀ b ∈ done, black b = true) ∧
      ∃ final : ArmChoices near → Cut G, ∀ choice,
        Cut.ArmDeletionHistory start J (whiteArmInputFinsets start black done choice) done (final choice) ∧
          (done = J → (final choice).blackSelected black = ∅) := by
  let start := old.eraseRoot x J hJ true
  let near := whiteArmIncidence start black done
  have hBlack (b : X) (hb : b ∈ done) : black b = true := by
    have hEdge : (b, x) ∈ start.blackSelected black := by
      rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ true]
      exact Finset.mem_image_of_mem _ (hDone hb)
    exact (Cut.mem_blackSelected.mp hEdge).2
  have hLegal (choice : ArmChoices near) :
      ∃ c, Cut.ArmDeletionHistory start J (whiteArmInputFinsets start black done choice) done c :=
    old.whiteRoot_armHistory_exists black hWhite hColor x hx J hJ true hDone
      (fun b hb => whiteArmInputFinsets_subset start black done choice ⟨b, hb⟩)
  choose final histories using hLegal
  refine ⟨hBlack, final, fun choice => ⟨histories choice, ?_⟩⟩
  intro hFull
  rw [old.whiteRoot_armHistory_blackSelected black hWhite hColor x hx J hJ true (histories choice),
    hFull, Finset.sdiff_self, Finset.image_empty]

/-- The matrix contribution of actual prefixes, divided by the old
white endpoint weights, is bounded by the product of the certificate's
local matrix factors. -/
theorem sum_whiteArmMatrix_le_factors (old : Cut G) (black : X → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (done : Finset X)
    (hBlack : ∀ b ∈ done, black b = true) (hDegree : ∀ v, G.degree v ≤ 4)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice)) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    (∑ choice : ArmChoices near,
      (∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black done choice a.val).card)) *
        ∏ v : WhiteArmRecipients start black,
          endpointWeight false ((final choice).profile v.val).1 ((final choice).profile v.val).2 /
            endpointWeight false (old.profile v.val).1 (old.profile v.val).2) ≤
      ∏ v : WhiteArmRecipients start black,
        matrixFactor (decide (0 < (old.profile v.val).1))
          ((old.cutNeighbors x).filter (G.Adj v.val)).card
          ((old.freshNeighbors x).filter (G.Adj v.val)).card
          (done.filter (G.Adj v.val)).card := by
  let start := old.eraseRoot x J hJ true
  let weight (v : X) (a b : ℕ) :=
    endpointWeight false a b / endpointWeight false (old.profile v).1 (old.profile v).2
  have hFormula := sum_whiteArmTerminalProfiles_eq_prod old black hColor x hx J hJ done
    hBlack final histories weight
  calc
    _ = ∏ v : WhiteArmRecipients start black,
        terminalSum (weight v.val) (old.profile v.val).1 (old.profile v.val).2
          (done.filter (G.Adj v.val)).card := by
      simpa only [terminalSum_eq_range] using hFormula
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => ?_
      · have hTotal := old.profile_fresh_sum v.val
        have hDegreeV := hDegree v.val
        have hOld : 0 < endpointWeight false (old.profile v.val).1 (old.profile v.val).2 :=
          white_endpointWeight_pos (by omega)
        refine terminalSum_nonneg _ ?_ _ _ _
        intro a b
        exact div_nonneg (white_endpointWeight_nonneg a b) hOld.le
      · obtain ⟨hOld, hCap⟩ := whiteArm_profile_range old x v.val (hDegree v.val)
        rw [show weight v.val = (fun a b =>
          endpointWeight false a b / endpointWeight false (old.profile v.val).1 (old.profile v.val).2) from rfl,
          terminalSum_div]
        exact matrixFactor_ge_terminal hOld hCap

/-- The prefix sum for the scalar exit uses Haar factors for the old
white spectators and the exit's extra endpoint weights where it
retains an input. The optional refinement discounts only live remote sites. -/
theorem sum_whiteArmScalar_le_factors (old : Cut G) (black : X → Bool)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (done : Finset X) (hDone : done ⊆ J)
    (hBlack : ∀ b ∈ done, black b = true) (hDegree : ∀ v, G.degree v ≤ 4) (extra : X → Bool)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black done) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black done choice) done (final choice))
    (useFar : Bool := false) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black done
    (∑ choice : ArmChoices near,
      (∏ a : ↥done, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black done choice a.val).card)) *
        ∏ v : WhiteArmRecipients start black,
          (beta false ((final choice).profile v.val).1 ((final choice).profile v.val).2 /
            endpointWeight false (old.profile v.val).1 (old.profile v.val).2) *
            if extra v.val then endpointWeight false 1
              ((old.profile v.val).1 + (old.profile v.val).2 + (done.filter (G.Adj v.val)).card) else 1) ≤
      ∏ v : WhiteArmRecipients start black,
        recipientScalarFactor useFar (old.profile v.val).1 (old.profile v.val).2
          ((old.cutNeighbors x).filter (G.Adj v.val)).card
          ((old.freshNeighbors x).filter (G.Adj v.val)).card
          (done.filter (G.Adj v.val)).card (extra v.val) := by
  let start := old.eraseRoot x J hJ true
  let exitWeight (v : X) := if extra v then
    endpointWeight false 1 ((old.profile v).1 + (old.profile v).2 + (done.filter (G.Adj v)).card) else 1
  let weight (v : X) (a b : ℕ) :=
    (beta false a b / endpointWeight false (old.profile v).1 (old.profile v).2) * exitWeight v
  have hFormula := sum_whiteArmTerminalProfiles_eq_prod old black hColor x hx J hJ done
    hBlack final histories weight
  calc
    _ = ∏ v : WhiteArmRecipients start black,
        terminalSum (weight v.val) (old.profile v.val).1 (old.profile v.val).2
          (done.filter (G.Adj v.val)).card := by
      simpa only [terminalSum_eq_range] using hFormula
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => ?_
      · let s := (old.profile v.val).1
        let t := (old.profile v.val).2
        let d := (done.filter (G.Adj v.val)).card
        have hSub : done.filter (G.Adj v.val) ⊆ old.freshNeighbors v.val := by
          intro a ha
          obtain ⟨haDone, hAdj⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset v.val a).mpr hAdj, (Finset.mem_sdiff.mp (hJ (hDone haDone))).2⟩
        have hCount : d ≤ (old.freshNeighbors v.val).card := Finset.card_le_card hSub
        have hSum : s + t + (old.freshNeighbors v.val).card = G.degree v.val := old.profile_fresh_sum v.val
        have hDegreeV := hDegree v.val
        have hOld : 0 < endpointWeight false s t := white_endpointWeight_pos (by omega)
        have hExit : 0 ≤ exitWeight v.val := by
          unfold exitWeight
          split
          · exact white_endpointWeight_nonneg _ _
          · norm_num
        rw [terminalSum_eq_range]
        refine Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) ?_
        have hjLe := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        change 0 ≤ (beta false (s + j) (t + (d - j)) / endpointWeight false s t) * exitWeight v.val
        exact mul_nonneg (div_nonneg (white_beta_pos (by omega)).le hOld.le) hExit
      · obtain ⟨hOld, hCap⟩ := whiteArm_profile_range old x v.val (hDegree v.val)
        rw [show weight v.val = (fun a b =>
          (beta false a b / endpointWeight false (old.profile v.val).1 (old.profile v.val).2) *
            exitWeight v.val) from rfl, terminalSum_mul, terminalSum_div]
        exact recipientScalarFactor_ge_terminal useFar (extra v.val) hOld hCap

end PEPSProofs.CheckerboardWhiteGeneration
