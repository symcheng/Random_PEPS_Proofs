import PEPSProofs.CheckerboardArmTree

/-! The continuation tree for a cut error satisfying the update bound on the even torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def cbArmError (R : CBArmData L) (B : Finset TV) :=
  checkerboardMarginNormalizedError B 512 R.raw

/-- Of the three available black-arm slots, the unused slots still contribute
a discount at the terminal. Each actual deletion spends one distance unit. -/
def cbArmCost (R : CBArmData L) (B : Finset TV) (d a n : ℕ) (c : Cut (TG)) :=
  (99999 / 100000 : ℝ) ^ (3 - a + n) * cbArmError R B (d - 1 - a + n) c

omit [Fact (2 < L)] in
theorem cbArm_cost_nonneg (R : CBArmData L) (B : Finset TV) (d a n : ℕ) (c : Cut (TG)) :
    0 ≤ cbArmCost R B d a n c := by
  exact mul_nonneg (pow_nonneg (by norm_num) _) (checkerboardMarginNormalizedError_nonneg _
    _ (by norm_num) _ _ _ (R.nonneg _))

theorem cbArm_cost_step (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV)
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase))
    (d a n : ℕ) (c : Cut (TG)) (x : TV) (hx : x ∈ c.selectedEndpoints) :
    cbArmCost R B d a (n + 1) c ≤
      cbGenerationUpdate c (checkerboardSevenBlack hEven phase) x (cbArmCost R B d a n) := by
  exact cbGeneration_margin hEven phase R B hR c x hx (d - 1 - a + n) (3 - a + n)

omit [Fact (2 < L)] in
theorem cbArm_white (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) :
    checkerboardSevenBlack hEven phase x = false := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact Bool.eq_false_iff.mpr fun h ↦ Finset.notMem_empty e
    (hw ▸ (Cut.mem_blackSelected.mpr ⟨he, h⟩))

omit [Fact (2 < L)] in
theorem cbArm_branch (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x) :
    let start := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    J.val ⊆ start.selected.image Prod.fst ∧
      (∀ v ∈ J.val, ∀ u ∈ J.val, ¬ (TG).Adj v u) ∧
      (∀ b ∈ J.val, checkerboardSevenBlack hEven phase b = true) := by
  intro start
  have he (b) (hb : b ∈ J.val) : (b, x) ∈ start.blackSelected (checkerboardSevenBlack hEven phase) := by
    unfold start
    rw [c.whiteRoot_eraseRoot_blackSelected _ hw (checkerboardSevenBlack_adj hEven phase)
      x (cbArm_white hEven phase c hw x hx)]
    exact Finset.mem_image_of_mem _ hb
  have hcol := fun b hb ↦ (Cut.mem_blackSelected.mp (he b hb)).2
  refine ⟨fun b hb ↦ Finset.mem_image_of_mem Prod.fst (Cut.mem_blackSelected.mp (he b hb)).1,
    fun v hv u hu h ↦ ?_, hcol⟩
  exact checkerboardSevenBlack_adj hEven phase h ((hcol v hv).trans (hcol u hu).symm)

theorem cbArm_card (c : Cut (TG)) (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x) :
    J.val.card ≤ 3 := by
  have hp := c.selectedEndpoints_profile_pos x hx
  have hn := Finset.card_le_card (Finset.mem_powerset.mp J.property)
  have ht := c.profile_fresh_sum x
  rw [torus_degree_four] at ht
  omega

def cbArmBranchPrice (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) :=
  let start := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let h := cbArm_branch hEven phase c hw x hx J
  cbArmTreePrice h.1 h.2.1 pick (checkerboardSevenBlack hEven phase)
    (cbArmCost R B d J.val.card) (cbArm_cost_nonneg R B d J.val.card)
    J.val.card (ArmContinuation.initial start J.val)

theorem cbArm_branch_bound (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase)) (hd : 10 < d) :
    (99999 / 100000 : ℝ) ^ 3 * cbArmError R B (d - 1) (c.child x J.val true) ≤
      cbArmBranchPrice hEven phase R B d c hw x hx J pick := by
  let start := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  have h := cbArm_branch hEven phase c hw x hx J
  have hstep := cbArm_tree_bound h.1 h.2.1 pick (checkerboardSevenBlack hEven phase)
    (cbArmCost R B d J.val.card) (cbArm_cost_nonneg R B d J.val.card) h.2.2
    (cbArm_cost_step hEven phase R B hR d J.val.card)
    J.val.card (ArmContinuation.initial start J.val)
  change cbArmCost R B d J.val.card J.val.card start ≤ _ at hstep
  have ha := cbArm_card c x hx J
  rw [cbArmCost, Nat.sub_add_cancel ha, Nat.sub_add_cancel (show J.val.card ≤ d - 1 by omega)] at hstep
  rw [c.child_eq_eraseRoot x J.val (Finset.mem_powerset.mp J.property)]
  exact hstep

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cbWhiteCharge (c : Cut G) (x : V) (X Y : ℝ) : ℝ :=
  if spectators c x = ∅ then (signedPrice false (c.profile x).1 (c.profile x).2 : ℝ) * X
  else cbGenerationCharge false (c.profile x).1 (c.profile x).2 X Y

theorem cbWhite_mono (c : Cut G) (x : V) (ho : 0 < (c.profile x).1)
    (ht : (c.profile x).1 + (c.profile x).2 < 4)
    {X Y X' Y' : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hX : X ≤ X') (hY : Y ≤ Y') :
    cbWhiteCharge c x X Y ≤ cbWhiteCharge c x X' Y' := by
  unfold cbWhiteCharge
  split
  · have hs : ∀ i j : Fin 4, 0 < i.val → i.val + j.val < 4 →
        0 ≤ signedPrice false i.val j.val := by decide +kernel
    refine mul_le_mul_of_nonneg_left hX ?_
    exact_mod_cast hs ⟨(c.profile x).1, by omega⟩ ⟨(c.profile x).2, by omega⟩ ho ht
  · have hp := cbGeneration_prices_nonneg false (c.profile x).1 (c.profile x).2
    simp only [cbGenerationCharge, Bool.false_eq_true, ite_false]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hX hp.1)
      (mul_le_mul_of_nonneg_left hY hp.2)) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul hX hY hy (hx.trans hX))) ?_)
    exact mul_nonneg (by norm_num) (le_min (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) hp.1))

def cbWhiteMatrix (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) :=
  ∑ J : Inputs c x, cbArmBranchPrice hEven phase R B d c hw x hx J (pick J) /
    (inputDivisor c x J : ℝ)

theorem cbWhite_matrix_bound (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r)
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase)) (hd : 10 < d) :
    cbArmInput c x true (fun a ↦ (99999 / 100000 : ℝ) ^ 3 * cbArmError R B (d - 1) a) ≤
      cbWhiteMatrix hEven phase R B d c hw x hx pick := by
  refine Finset.sum_le_sum fun J _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  exact cbArm_branch_bound hEven phase R B d c hw x hx J (pick J) hR hd

def cbWhiteScalar (R : CBArmData L) (B : Finset TV) (d : ℕ) (c : Cut (TG)) (black : TV → Bool) (x : TV) :=
  cbWardSpectatorFactor c black x * cbArmInput c x false (fun a ↦ (99999 / 100000 : ℝ) ^ 3 * cbArmError R B (d - 1) a)

omit [Fact (2 < L)] in
theorem cbWhite_input_nonneg (R : CBArmData L) (B : Finset TV) (d : ℕ) (c : Cut (TG)) (x : TV) (k : Bool) :
    0 ≤ cbArmInput c x k (fun a ↦ (99999 / 100000 : ℝ) ^ 3 * cbArmError R B (d - 1) a) := by
  refine cbArm_input_nonneg c x k fun a ↦ mul_nonneg (by positivity) ?_
  exact checkerboardMarginNormalizedError_nonneg _ _ (by norm_num) _ _ _
    (R.nonneg _)

/-- The actual matrix tree and scalar input at the white root give the price before
the layout-dependent estimates. The order may be chosen separately for every J. -/
theorem cbWhite_torus (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r)
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase)) (hd : 10 < d) (hf : (c.freshNeighbors x).Nonempty) :
    (99999 / 100000 : ℝ) ^ 4 * cbArmError R B d c ≤
      cbWhiteCharge c x (cbWhiteMatrix hEven phase R B d c hw x hx pick)
        (cbWhiteScalar R B d c (checkerboardSevenBlack hEven phase) x) := by
  let black := checkerboardSevenBlack hEven phase
  let f : Cut (TG) → ℝ := fun a ↦ (99999 / 100000 : ℝ) ^ 3 * cbArmError R B (d - 1) a
  have hp := c.selectedEndpoints_profile_pos x hx
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by
    have hsum := c.profile_fresh_sum x
    rw [torus_degree_four] at hsum
    have hne := Finset.card_pos.mpr hf
    omega
  have hu := cbGeneration_margin hEven phase R B hR c x hx (d - 1) 3
  dsimp only at hu
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hu
  have hv : cbGenerationUpdate c black x f =
      cbWhiteCharge c x (cbArmInput c x true f) (cbWhiteScalar R B d c black x) := by
    rw [cbGenerationUpdate, ite_eq_right (Finset.nonempty_iff_ne_empty.mp hf)]
    simp only [cbGenerationStep, black, cbArmInput, cbWhiteCharge, cbArm_white hEven phase c hw x hx,
      cbWhiteScalar, cbWardSpectatorFactor, f]
  refine hu.trans (hv.le.trans ?_)
  exact cbWhite_mono c x hp ht (cbWhite_input_nonneg R B d c x true)
    (mul_nonneg (cbWard_spectator_nonneg c black x) (cbWhite_input_nonneg R B d c x false))
    (cbWhite_matrix_bound hEven phase R B d c hw x hx pick hR hd) le_rfl

end PEPSProofs.ReadoutBorn
