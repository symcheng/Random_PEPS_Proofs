import PEPSProofs.CheckerboardWhiteGenerationActualTariff
import PEPSProofs.CheckerboardWhiteGenerationFrontierProduct

/-! Evaluate the complete matrix continuation using the actual all-white
stopping prices and the white-generation numerical factors. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

open FrontierFive
open ReadoutBorn

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

/-- The product of terminal endpoint weights has value one on the empty
frontier. Recording this unit allows the singleton estimate to remove it. -/
def whiteArmFullStop (c : Cut G) (black : X → Bool) : ℚ :=
  CheckerboardStar.generalStopPrice c black + if c.selected = ∅ then 1 else 0

theorem whiteArmFullStop_eq (start c : Cut G) (black : X → Bool)
    {arms done : Finset X} {inputs : X → Finset X}
    (history : Cut.ArmDeletionHistory start arms inputs done c)
    (hWhite : c.blackSelected black = ∅) (hDegree : ∀ v, G.degree v ≤ 4) :
    whiteArmFullStop c black =
      ∏ v : WhiteArmRecipients start black, endpointWeight false (c.profile v.val).1 (c.profile v.val).2 := by
  rw [whiteArmFullStop, generalStopPrice_eq_whiteArmRecipients start c black history hWhite hDegree]
  split
  · rename_i h
    have hZero (v : X) : (c.profile v).1 = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        Finset.notMem_empty _ (h ▸ Cut.mem_selectedAt.mp hz)
    simp [endpointWeight, hZero]
  · exact add_zero _

/-- Across all retained inputs to the black arms, the full
all-white terminal products are bounded by the old spectator product
times the certificate's matrix factors. -/
theorem sum_whiteArmFullStop_le_factors (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (hDegree : ∀ v, G.degree v ≤ 4)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black J) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black J choice) J (final choice)) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black J
    let oldWeight (v : WhiteArmRecipients start black) :=
      endpointWeight false (old.profile v.val).1 (old.profile v.val).2
    (∑ choice : ArmChoices near,
      (∏ a : ↥J, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black J choice a.val).card)) *
        whiteArmFullStop (final choice) black) ≤
      (∏ v, oldWeight v) *
        ∏ v : WhiteArmRecipients start black,
          matrixFactor (decide (0 < (old.profile v.val).1))
            ((old.cutNeighbors x).filter (G.Adj v.val)).card
            ((old.freshNeighbors x).filter (G.Adj v.val)).card
            (J.filter (G.Adj v.val)).card := by
  let start := old.eraseRoot x J hJ true
  let near := whiteArmIncidence start black J
  let oldWeight (v : WhiteArmRecipients start black) :=
    endpointWeight false (old.profile v.val).1 (old.profile v.val).2
  let terminalWeight (choice : ArmChoices near) (v : WhiteArmRecipients start black) :=
    endpointWeight false ((final choice).profile v.val).1 ((final choice).profile v.val).2
  let omittedWeight (choice : ArmChoices near) :=
    ∏ a : ↥J, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
      (whiteArmInputFinsets start black J choice a.val).card)
  let W := ∏ v, oldWeight v
  have hW : 0 < W := by
    apply Finset.prod_pos
    intro v _
    have hProfile := old.profile_fresh_sum v.val
    have hDim := hDegree v.val
    exact white_endpointWeight_pos (by omega)
  have hBlack (b : X) (hb : b ∈ J) : black b = true := by
    have he : (b, x) ∈ start.blackSelected black := by
      rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ true]
      exact Finset.mem_image_of_mem _ hb
    exact (Cut.mem_blackSelected.mp he).2
  have hNormalized := sum_whiteArmMatrix_le_factors old black hColor x hx J hJ J hBlack
    hDegree final histories
  calc
    _ ≤ ∑ choice : ArmChoices near, omittedWeight choice * ∏ v, terminalWeight choice v := by
      refine Finset.sum_le_sum fun choice _ => mul_le_mul_of_nonneg_left ?_ ?_
      · exact (whiteArmFullStop_eq start (final choice) black (histories choice)
          (old.whiteRoot_armHistory_complete_white black hWhite hColor x hx J hJ true (histories choice))
          hDegree).le
      · exact Finset.prod_nonneg fun _ _ => by positivity
    _ = W * ∑ choice : ArmChoices near, omittedWeight choice *
          ∏ v, terminalWeight choice v / oldWeight v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro choice _
      rw [Finset.prod_div_distrib]
      change _ = W * (omittedWeight choice * ((∏ v, terminalWeight choice v) / W))
      rw [mul_left_comm W, mul_div_cancel₀ _ hW.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hNormalized hW.le

theorem sum_whiteArmStopPrice_le_factors (old : Cut G) (black : X → Bool)
    (hWhite : old.blackSelected black = ∅)
    (hColor : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : X) (hx : black x = false)
    (J : Finset X) (hJ : J ⊆ old.freshNeighbors x) (hDegree : ∀ v, G.degree v ≤ 4)
    (final : ArmChoices (whiteArmIncidence (old.eraseRoot x J hJ true) black J) → Cut G)
    (histories : ∀ choice,
      Cut.ArmDeletionHistory (old.eraseRoot x J hJ true) J
        (whiteArmInputFinsets (old.eraseRoot x J hJ true) black J choice) J (final choice)) :
    let start := old.eraseRoot x J hJ true
    let near := whiteArmIncidence start black J
    let oldWeight (v : WhiteArmRecipients start black) :=
      endpointWeight false (old.profile v.val).1 (old.profile v.val).2
    (∑ choice : ArmChoices near,
      (∏ a : ↥J, 1 / (6 : ℚ) ^ ((start.freshNeighbors a.val).card -
        (whiteArmInputFinsets start black J choice a.val).card)) *
        CheckerboardStar.generalStopPrice (final choice) black) ≤
      (∏ v, oldWeight v) *
        ∏ v : WhiteArmRecipients start black,
          matrixFactor (decide (0 < (old.profile v.val).1))
            ((old.cutNeighbors x).filter (G.Adj v.val)).card
            ((old.freshNeighbors x).filter (G.Adj v.val)).card
            (J.filter (G.Adj v.val)).card := by
  intro start near oldWeight
  refine le_trans ?_ (sum_whiteArmFullStop_le_factors old black hWhite hColor x hx J hJ hDegree final histories)
  refine Finset.sum_le_sum fun choice _ ↦ mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact le_add_of_nonneg_right (by split <;> norm_num)

end PEPSProofs.CheckerboardWhiteGeneration
