import PEPSProofs.CheckerboardArmOmission
import PEPSProofs.CheckerboardArmComparison

/-! Reduce the full matrix product to visible recipients in the white layout. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem cbArm_matrix_remote (selected : Bool) (h : ℕ) (hcap : h ≤ 3) :
    matrixFactor selected h 0 0 = 1 := by
  interval_cases h <;> cases selected <;> decide +kernel

def cbArmSpectatorWeight (c : Cut (TG)) (x : TV) : ℚ :=
  ∏ v ∈ spectators c x, endpointWeight false (c.profile v).1 (c.profile v).2

omit [Fact (2 < L)] in
theorem cbArm_spectator_weight (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (∏ v : WhiteArmRecipients a black,
        endpointWeight false (c.profile v.val).1 (c.profile v.val).2) = cbArmSpectatorWeight c x := by
  intro a black
  have he : (cbArmSelected c a black).image Subtype.val = spectators c x :=
    cbArm_selected_image hEven phase c hw x J
  rw [cbArmSpectatorWeight, ← he, Finset.prod_image Subtype.val_injective.injOn]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  have hz : (c.profile v.val).1 = 0 := by simpa [cbArmSelected] using hv
  rw [hz]
  rfl

theorem cbArm_root_price (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) :
    generalStopPrice c (checkerboardSevenBlack hEven phase) =
      endpointWeight false (c.profile x).1 (c.profile x).2 * cbArmSpectatorWeight c x := by
  have hne : c.selected ≠ ∅ := by
    obtain ⟨e, he, _⟩ := Finset.mem_image.mp hx
    exact Finset.nonempty_iff_ne_empty.mp ⟨e, he⟩
  have hOne : mixedFactor 0 = 1 := by decide +kernel
  rw [generalStopPrice, ite_eq_right hne, hw, Finset.card_empty, hOne, one_mul,
    cbArmSpectatorWeight, spectators, Finset.mul_prod_erase _ (fun v ↦ endpointWeight false (c.profile v).1 (c.profile v).2)
       (show x ∈ c.selected.image Prod.fst from hx)]
  change (∏ v ∈ c.selected.image Prod.fst,
    weight (checkerboardSevenBlack hEven phase v) (c.profile v).1 (c.profile v).2) = _
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [cbArm_white hEven phase c hw v hv, endpointWeight_eq_star_weight]
  have h := c.profile_fresh_sum v
  rw [torus_degree_four] at h
  omega

def cbArmNearMatrix (c a : Cut (TG)) (black : TV → Bool) (x : TV) (J : Finset TV) : ℚ :=
  ∏ v ∈ cbArmVisible c a black x,
    matrixFactor (decide (0 < (c.profile v.val).1))
      ((c.cutNeighbors x).filter ((TG).Adj v.val)).card
      ((c.freshNeighbors x).filter ((TG).Adj v.val)).card
      (J.filter ((TG).Adj v.val)).card

theorem cbArm_visible_product (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hf : (c.freshNeighbors x).Nonempty) (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmProduct c black x J.val (Finset.mem_powerset.mp J.property) =
      (∏ b ∈ J.val, cbArmBase a b) *
        ((cbArmSpectatorWeight c x : ℝ) * (cbArmNearMatrix c a black x J.val : ℝ)) := by
  intro a black
  have hc : (c.cutNeighbors x).card ≤ 3 := by
    have hh := c.profile_fresh_sum x
    rw [c.profile_sum, torus_degree_four] at hh
    have hpos := Finset.card_pos.mpr hf
    omega
  have he := cbArm_spectator_weight hEven phase c hw x J
  dsimp only at he
  unfold cbArmProduct cbArmNearMatrix
  dsimp only
  rw [← Rat.cast_prod, he, ← Rat.cast_prod]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg Rat.cast ?_))
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  have hz : ((c.freshNeighbors x).filter ((TG).Adj v.val)).card = 0 := by
    simpa [cbArmVisible] using hv
  have hs := Finset.card_le_card
    (Finset.filter_subset_filter ((TG).Adj v.val) (Finset.mem_powerset.mp J.property))
  have hJ : (J.val.filter ((TG).Adj v.val)).card = 0 := by omega
  rw [hz, hJ]
  exact cbArm_matrix_remote _ _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hc)

theorem cbArm_weight_lower (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val) (hn : b ∉ done)
    (hs : spectators c x = ∅)
    (K : Finset TV) (hK : K ⊆ (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true).freshNeighbors b) :
    cbArmWhiteWeight c done K ≤ (cbArmLowerWeight c x done K : ℝ) := by
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let black := checkerboardSevenBlack hEven phase
  have hb' := (cbArm_branch hEven phase c hw x hx J).2.2 b hb
  rw [cbArmWhiteWeight, ← Rat.cast_prod, Rat.cast_le, cbArmLowerWeight]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ white_endpointWeight_nonneg _ _) fun v hv ↦ ?_
  have hmem := hK hv
  obtain ⟨hadj, hl⟩ := Finset.mem_sdiff.mp hmem
  have hc : black v = false := Bool.eq_false_iff.mpr fun he ↦
    checkerboardSevenBlack_adj hEven phase (((TG).mem_neighborFinset b v).mp hadj) (hb'.trans he.symm)
  let w : WhiteArmRecipients a black := ⟨v, hc, hl⟩
  refine white_endpointWeight_trace_antitone (Nat.add_le_add_right
    (whiteArm_profile_range c x v (torus_degree_four v).le).1 _) ?_
  rw [show (c.profile v).1 = 0 from singleton_recipient_zero c black x J.val _ hs w, Nat.zero_add]
  exact singleton_extra_cap c black x J.val _ done hd b hb hn w hmem (torus_degree_four v).le

omit [Fact (2 < L)] in
theorem cbArm_prefix_price (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (done : Finset TV) (hd : done ⊆ J.val) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (∏ v : ↥done, cbArmBase a v.val / (6 : ℝ) ^ (a.freshNeighbors v.val).card) =
      (∏ v ∈ done, cbArmBase a v) * (cbArmOmitWeight c a black x done : ℝ) := by
  intro a black
  have he := cbArm_omit_weight hEven phase c hw x hx J done hd
  dsimp only at he
  rw [← he, Rat.cast_prod, ← Finset.prod_coe_sort done (cbArmBase a), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  push_cast
  ring

theorem cbArm_lower_sum (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (done : Finset TV) (hd : done ⊆ J.val)
    (hs : spectators c x = ∅) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    (∑ b ∈ J.val \ done, cbArmExtra a b * cbArmWeighted (a.freshNeighbors b) (cbArmWhiteWeight c done)) ≤
      ∑ b ∈ J.val \ done, cbArmExtra a b *
        cbArmWeighted (a.freshNeighbors b) (fun K ↦ (cbArmLowerWeight c x done K : ℝ)) := by
  intro a
  refine Finset.sum_le_sum fun b h ↦ mul_le_mul_of_nonneg_left ?_ (cbArm_extra_nonneg a b)
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp h
  refine Finset.sum_le_sum fun K hK ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  exact cbArm_weight_lower hEven phase c hw x hx J done hd b hb hn hs K
    (Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2)

def cbArmLocalMatrix (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) : ℝ :=
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let coeff (S : Finset TV) := ∏ b ∈ S, cbArmBase a b
  let price := coeff J.val * (cbArmNearMatrix c a black x J.val : ℝ)
  if spectators c x = ∅ then
    let done := ArmContinuation.scheduledDone J.val pick (J.val.card - 1) ∅
    price - coeff J.val * (cbArmOmitWeight c a black x J.val : ℝ) +
      coeff done * (cbArmOmitWeight c a black x done : ℝ) *
        ∑ b ∈ J.val \ done, cbArmExtra a b *
          cbArmWeighted (a.freshNeighbors b) (fun K ↦ (cbArmLowerWeight c x done K : ℝ))
  else price

theorem cbArm_local_matrix (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : (c.freshNeighbors x).Nonempty) (pick : ∀ r : Finset TV, r.Nonempty → ↥r) :
    cbArmMatrixPrice c (checkerboardSevenBlack hEven phase) x J pick ≤
      (cbArmSpectatorWeight c x : ℝ) *
        cbArmLocalMatrix c (checkerboardSevenBlack hEven phase) x J pick := by
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let done := ArmContinuation.scheduledDone J.val pick (J.val.card - 1) ∅
  have hd : done ⊆ J.val := ArmContinuation.scheduledDone_subset _ _ _ _ (Finset.empty_subset _)
  have hp := cbArm_visible_product hEven phase c hw x hf J
  dsimp only at hp
  unfold cbArmMatrixPrice cbArmLocalMatrix
  dsimp only
  rw [hp]
  split
  · rename_i hs
    have hw' : cbArmSpectatorWeight c x = 1 := by rw [cbArmSpectatorWeight, hs, Finset.prod_empty]
    rw [hw', Rat.cast_one, one_mul, one_mul, cbArm_prefix_price hEven phase c hw x hx J J.val le_rfl]
    refine add_le_add le_rfl ?_
    have he := cbArm_prefix_price hEven phase c hw x hx J done hd
    dsimp only at he
    rw [← he]
    refine mul_le_mul_of_nonneg_left (cbArm_lower_sum hEven phase c hw x hx J done hd hs) ?_
    exact Finset.prod_nonneg fun v _ ↦ div_nonneg (cbArm_base_nonneg a v.val) (by positivity)
  · exact (mul_left_comm _ _ _).le

end PEPSProofs.ReadoutBorn
