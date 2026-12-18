import PEPSProofs.CheckerboardArmRebate
import PEPSProofs.CheckerboardArmTorus

/-! Matrix terminals of an actual white generation, including the empty input. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

omit [Fact (2 < L)] in
theorem cbArm_error_empty (R : CBArmData L) (B : Finset TV) (d : ℕ) (c : Cut (TG))
    (hc : c.selected = ∅) : cbArmError R B d c = 0 := by
  unfold cbArmError checkerboardMarginNormalizedError
  simp [R.empty c hc]

omit [Fact (2 < L)] in
theorem cbArm_terminal (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d a n : ℕ)
    (hd : 10 < d) (ha : a ≤ 3) (hn : n ≤ a) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (c : Cut (TG)) (hc : c.BlackStar (checkerboardSevenBlack hEven phase)) :
    cbArmCost R B d a n c ≤ (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  refine le_trans ?_ (hstop (d - 1 - a + n) (by omega) c hc)
  refine mul_le_of_le_one_left ?_ (pow_le_one₀ (by norm_num) (by norm_num))
  exact checkerboardMarginNormalizedError_nonneg _ _ (by norm_num) _ _ _
      (R.nonneg _)

theorem cbArm_torus_product (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ)) :
    let black := checkerboardSevenBlack hEven phase
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let h := cbArm_branch hEven phase c hw x hx J
    let cost := cbArmCost R B d J.val.card
    let hn := cbArm_cost_nonneg R B d J.val.card
    (cbArmCostTree h.1 h.2.1 pick black cost hn).matrixMass J.val.card (ArmContinuation.initial a J.val) ≤
      cbArmProduct c black x J.val (Finset.mem_powerset.mp J.property) - cbArmRebate a J.val := by
  intro black a h cost hn
  refine cbArm_matrix_initial pick black cost hn c hw (checkerboardSevenBlack_adj hEven phase) x
    (cbArm_white hEven phase c hw x hx) J.val _ ?_ h.1 h.2.1 ?_
  · intro v
    rw [torus_degree_four]
  · exact cbArm_terminal hEven phase R B d _ _ hd (cbArm_card c x hx J) (Nat.zero_le _) hstop

omit [Fact (2 < L)] in
theorem cbArm_old_endpoint (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x) (hs : spectators c x ≠ ∅) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    ∃ v ∈ a.selectedEndpoints, v ∉ J.val := by
  intro a
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
  refine ⟨v, ?_, fun hj ↦ Bool.false_ne_true ((cbArm_white hEven phase c hw v hv).symm.trans
    ((cbArm_branch hEven phase c hw x hx J).2.2 v hj))⟩
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hne⟩))

/-- Every matrix term at a root with another white spectator has the plain
product bound. Neither singleton correction is present. -/
theorem cbArm_torus_old (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hs : spectators c x ≠ ∅) :
    let black := checkerboardSevenBlack hEven phase
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let h := cbArm_branch hEven phase c hw x hx J
    let cost := cbArmCost R B d J.val.card
    let hn := cbArm_cost_nonneg R B d J.val.card
    cbArmMatrixTotal h.1 h.2.1 pick black cost hn J.val.card (ArmContinuation.initial a J.val) ≤
      cbArmProduct c black x J.val (Finset.mem_powerset.mp J.property) := by
  intro black a h cost hn
  have hold := cbArm_old_endpoint hEven phase c hw x hx J hs
  rw [cbArm_old_matrix _ _ _ _ _ _ hold]
  have he : a.selected.image Prod.fst ≠ J.val := by
    obtain ⟨v, hv, hvJ⟩ := hold
    exact fun h ↦ hvJ (h ▸ (show v ∈ a.selected.image Prod.fst from hv))
  have hp := cbArm_torus_product hEven phase R B d c hw x hx J pick hd hstop
  dsimp only at hp
  rw [cbArmRebate, ite_eq_right he, sub_zero] at hp
  exact hp

end PEPSProofs.ReadoutBorn
