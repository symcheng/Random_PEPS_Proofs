import PEPSProofs.CheckerboardArmTerminal
import PEPSProofs.CheckerboardWhiteGenerationScalarExit

/-! The true and traced inputs at the last arm and the general white terminal bound. -/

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
theorem cbArm_no_spectators (c : Cut (TG)) (b : TV) (hs : spectators c b = ∅) :
    c.selected.filter (fun e ↦ e.1 ≠ b) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨he, hn⟩ := Finset.mem_filter.mp he
  have hm : e.1 ∈ spectators c b := Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ he⟩
  exact Finset.notMem_empty _ (hs ▸ hm)

omit [Fact (2 < L)] in
theorem cbArm_input_eq_traced (c : Cut (TG)) (b : TV) (hs : spectators c b = ∅)
    (f : Cut (TG) → ℝ) : cbArmInput c b true f = cbArmInput c b false f := by
  have hch (K : Finset TV) : c.child b K true = c.child b K false := by
    simp [Cut.child, Cut.eraseRoot, cbArm_no_spectators c b hs]
  simp only [cbArmInput, hch]

omit [Fact (2 < L)] in
theorem cbArm_black_traced (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (b : TV) (hb : checkerboardSevenBlack hEven phase b = true)
    (K : Finset TV) (hK : K ⊆ c.freshNeighbors b) :
    (c.eraseRoot b K hK false).BlackStar (checkerboardSevenBlack hEven phase) := by
  have hw : (c.eraseRoot b K hK false).blackSelected (checkerboardSevenBlack hEven phase) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨he, hv⟩ := Cut.mem_blackSelected.mp he
    simp only [Cut.eraseRoot, Bool.false_eq_true, ite_false, Finset.empty_union] at he
    obtain ⟨v, h, rfl⟩ := Finset.mem_image.mp he
    have hadj := ((TG).mem_neighborFinset b v).mp (Finset.mem_sdiff.mp (hK h)).1
    exact checkerboardSevenBlack_adj hEven phase hadj (hb.trans hv.symm)
  simp [Cut.BlackStar, hw]

def cbArmWeighted (F : Finset TV) (g : Finset TV → ℝ) : ℝ :=
  ∑ K ∈ F.powerset.erase ∅, g K / (6 : ℝ) ^ (F.card - K.card)

omit [Fact (2 < L)] in
theorem cbArm_traced_le (c : Cut (TG)) (b : TV) (f : Cut (TG) → ℝ)
    (hf : ∀ y, y.selected = ∅ → f y = 0)
    (g : Finset TV → ℝ)
    (hg : ∀ K (hK : K ⊆ c.freshNeighbors b), K ≠ ∅ → f (c.eraseRoot b K hK false) ≤ g K) :
    cbArmInput c b false f ≤ cbArmWeighted (c.freshNeighbors b) g := by
  rw [cbArm_input_sum, ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _)),
    hf _ (by simp [Cut.child, Cut.eraseRoot]), zero_div, add_zero]
  refine Finset.sum_le_sum fun K hk ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
  rw [c.child_eq_eraseRoot b K (Finset.mem_powerset.mp hk)]
  exact hg K _ hne

def cbArmWhiteWeight (c : Cut (TG)) (done K : Finset TV) : ℝ :=
  ∏ v ∈ K, (endpointWeight false 1
    ((c.profile v).1 + (c.profile v).2 + (done.filter ((TG).Adj v)).card) : ℝ)

theorem cbArm_input_white (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (n : ℕ) (s : ArmContinuation (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) J.val (n + 1))
    (b : ↥(J.val \ s.done)) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    cbArmInput s.cut b.val false (cbArmCost R B d J.val.card n) ≤
      cbArmWeighted (a.freshNeighbors b.val) (cbArmWhiteWeight c s.done) := by
  intro a
  have h := cbArm_branch hEven phase c hw x hx J
  have hb := h.2.2 b.val (Finset.mem_sdiff.mp b.property).1
  have hl := s.cut.root_not_removed b.val
    (s.cut.selectedEndpoints_profile_pos _ (cbArm_remaining h.1 s b.property))
  have hn : n ≤ J.val.card := by
    have hh := Finset.card_le_card (Finset.sdiff_subset (s := J.val) (t := s.done))
    rw [s.count_remaining] at hh
    omega
  rw [← cbArm_fresh h.2.1 s b]
  refine cbArm_traced_le _ _ _ (fun y hy ↦ ?_) _ ?_
  · rw [cbArmCost, cbArm_error_empty _ _ _ y hy, mul_zero]
  intro K hK hne
  refine (cbArm_terminal hEven phase R B d _ n hd (cbArm_card c x hx J) hn hstop _
    (cbArm_black_traced hEven phase s.cut b.val hb K hK)).trans ?_
  rw [whiteRoot_matrix_armHistory_scalarExit_stopPrice c _ (checkerboardSevenBlack_adj hEven phase)
    (fun v ↦ (torus_degree_four v).le) x (cbArm_white hEven phase c hw x hx) J.val _ s.history
    b.val hl hb K hK, ite_eq_right hne, Rat.cast_prod]
  exact le_rfl

theorem cbArm_last_white (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hs : spectators c x = ∅)
    (s : ArmContinuation (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) J.val 1)
    (he : ∀ v ∈ s.done, s.inputs v = ∅) (b : ↥(J.val \ s.done)) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    cbArmInput s.cut b.val true (cbArmCost R B d J.val.card 0) ≤
      cbArmWeighted (a.freshNeighbors b.val) (cbArmWhiteWeight c s.done) := by
  have h := cbArm_branch hEven phase c hw x hx J
  have hlast : J.val \ s.done = {b.val} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨b.property, fun v hv ↦
      Finset.card_le_one.mp s.count_remaining.le v hv b.val b.property⟩
  have hs' := (c.whiteSingleton_armHistory_spectators_empty_iff x hs _ s.history
    h.2.1 b.val hlast).mpr he
  rw [cbArm_input_eq_traced _ _ hs']
  exact cbArm_input_white hEven phase R B d c hw x hx J hd hstop 0 s b

end PEPSProofs.ReadoutBorn
