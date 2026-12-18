import PEPSProofs.CheckerboardArmFar

/-! Compute the empty scalar-prefix deduction in the certificate's recipient coordinates. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem cbArm_count_incidence {A R : Type*} [Fintype A] [Fintype R]
    (near : A → R → Prop) [DecidableRel near] :
    (∑ a : A, Fintype.card {v : R // near a v}) =
      ∑ v : R, Fintype.card {a : A // near a v} := by
  simp only [Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_comm

def cbArmOmitWeight (c a : Cut (TG)) (black : TV → Bool) (x : TV) (done : Finset TV) : ℚ :=
  1 / (6 : ℚ) ^ (∑ v ∈ cbArmVisible c a black x, (done.filter ((TG).Adj v.val)).card)

omit [Fact (2 < L)] in
theorem cbArm_omit_weight (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (done : Finset TV) (hd : done ⊆ J.val) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (∏ u : ↥done, 1 / (6 : ℚ) ^ (a.freshNeighbors u.val).card) =
      cbArmOmitWeight c a black x done := by
  intro a black
  have h := cbArm_branch hEven phase c hw x hx J
  have hb (u : ↥done) := h.2.2 u.val (hd u.property)
  have he := cbArm_count_incidence (whiteArmIncidence a black done)
  simp only [whiteArmIncidence_fresh_card a black done (checkerboardSevenBlack_adj hEven phase)
    _ (hb _), whiteArmIncidence_arrival_card] at he
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, he]
  unfold cbArmOmitWeight
  congr 2
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  have hzero : ((c.freshNeighbors x).filter ((TG).Adj v.val)).card = 0 := by
    simpa [cbArmVisible] using hv
  have hsub := Finset.card_le_card
    (Finset.filter_subset_filter ((TG).Adj v.val) (hd.trans (Finset.mem_powerset.mp J.property)))
  omega

def cbArmLowerWeight (c : Cut (TG)) (x : TV) (done K : Finset TV) : ℚ :=
  ∏ v ∈ K, endpointWeight false 1 (((c.cutNeighbors x).filter ((TG).Adj v)).card +
    (done.filter ((TG).Adj v)).card)

omit [Fact (2 < L)] in
theorem cbArm_omit_term (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val)
    (K : Finset TV) (hK : K ⊆ (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true).freshNeighbors b) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    whiteScalarOmitted c a black x done (fun v ↦ decide (v ∈ K)) =
      cbArmOmitWeight c a black x done * cbArmLowerWeight c x done K := by
  intro a black
  have hb' := (cbArm_branch hEven phase c hw x hx J).2.2 b hb
  unfold whiteScalarOmitted cbArmLowerWeight
  rw [cbArm_omit_weight hEven phase c hw x hx J done hd]
  simp only [singletonExit, decide_eq_true_eq, ← Finset.prod_filter]
  refine congrArg (_ * ·) (Finset.prod_bij (fun v _ ↦ v.val) ?_ ?_ ?_ ?_)
  · exact fun _ hv ↦ (Finset.mem_filter.mp hv).2
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro v hv
    obtain ⟨hadj, hl⟩ := Finset.mem_sdiff.mp (hK hv)
    have hc : black v = false := Bool.eq_false_iff.mpr fun he ↦
      checkerboardSevenBlack_adj hEven phase (((TG).mem_neighborFinset b v).mp hadj) (hb'.trans he.symm)
    exact ⟨⟨v, hc, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  · intros
    rfl

omit [Fact (2 < L)] in
theorem cbArm_singleton_prices (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hs : spectators c x = ∅) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmFarFactor c a black x = 1 ∧
      (∏ v : WhiteArmRecipients a black,
        endpointWeight false (c.profile v.val).1 (c.profile v.val).2) = 1 := by
  intro a black
  have hm := cbArm_far_count hEven phase c hw x hx J
  dsimp only at hm
  have hsel : cbArmSelected c a black = ∅ := Finset.image_eq_empty.mp
    ((cbArm_selected_image hEven phase c hw x J).trans hs)
  constructor
  · unfold cbArmFarFactor
    rw [← hm, hsel, Finset.empty_sdiff, Finset.card_empty, pow_zero]
  · refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [singleton_recipient_zero c black x J.val (Finset.mem_powerset.mp J.property) hs v]
    rfl

theorem cbArm_singleton_factor (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val)
    (hs : spectators c x = ∅) (hl : J.val \ done = {b})
    (K : Finset TV) (hK : K ⊆ (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true).freshNeighbors b) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    whiteScalarPrice c a black x done (fun v ↦ decide (v ∈ K)) true (skipWhiteEmpty c x J.val done b) =
      cbArmNear c a black x done (fun v ↦ decide (v ∈ K)) -
        cbArmOmitWeight c a black x done * cbArmLowerWeight c x done K := by
  intro a black
  have h := cbArm_factors_split hEven phase c hw x hx J hf done hd b hb K hK
  have he := cbArm_omit_term hEven phase c hw x hx J done hd b hb K hK
  have hp := (cbArm_singleton_prices hEven phase c hw x hx J hs).1
  have hskip : skipWhiteEmpty c x J.val done b = true := decide_eq_true ⟨hs, hl⟩
  dsimp only at h he
  unfold cbArmFactors at h
  simp only [whiteScalarPrice, hskip, ite_true]
  rw [h, he, hp, mul_one]

/-- The last, isolated scalar emission, in the same two sums as the
certificate. The stop deduction includes the lowered weight of each kept
input. The star deduction multiplies the price of that particular star. -/
theorem cbArm_singleton_scalar_split (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val)
    (hs : spectators c x = ∅) (hl : J.val \ done = {b}) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let near := cbArmNear c a black x done
    let fresh := a.freshNeighbors b
    let omitted := cbArmOmitWeight c a black x done
    cbArmScalarProduct c black x J done b =
      (∏ v ∈ done, cbArmBase a v) * cbArmScalarRate a b *
        min (cbArmWeighted fresh fun K ↦
          ((near (fun v ↦ decide (v ∈ K)) - omitted * cbArmLowerWeight c x done K : ℚ) : ℝ))
          (cbArmWeighted fresh fun K ↦
            (near (fun _ ↦ false) : ℝ) * cbArmSource false b K -
              (omitted : ℝ) * cbArmSource false b K) := by
  intro a black near fresh omitted
  have hw' := (cbArm_singleton_prices hEven phase c hw x hx J hs).2
  have hrest : J.val \ insert b done = ∅ := by rw [Finset.sdiff_insert, hl]; simp
  have he := cbArm_singleton_factor hEven phase c hw x hx J hf done hd b hb hs hl
  have he' := he ∅ (Finset.empty_subset _)
  simp only [Finset.notMem_empty, decide_false, cbArmLowerWeight, Finset.prod_empty, mul_one] at he'
  unfold cbArmScalarProduct
  dsimp only
  rw [hw', hrest, Finset.prod_empty, Rat.cast_one, mul_one, one_mul, he', Rat.cast_sub]
  refine congrArg (_ * ·) (congrArg₂ min ?_ ?_)
  · refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hu := he K (Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2)
    dsimp only at hu ⊢
    rw [hu]
  · rw [cbArmWeighted, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← mul_div_assoc, sub_mul]

end PEPSProofs.ReadoutBorn
