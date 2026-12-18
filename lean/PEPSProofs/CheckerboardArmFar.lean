import PEPSProofs.CheckerboardArmScalar

/-! Remote white spectators contribute the exact exponent used by the layout certificate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def cbArmVisible (c a : Cut (TG)) (black : TV → Bool) (x : TV) :=
  Finset.univ.filter fun v : WhiteArmRecipients a black ↦
    0 < ((c.freshNeighbors x).filter ((TG).Adj v.val)).card

def cbArmSelected (c a : Cut (TG)) (black : TV → Bool) :=
  Finset.univ.filter fun v : WhiteArmRecipients a black ↦ 0 < (c.profile v.val).1

omit [Fact (2 < L)] in
theorem cbArm_selected_iff (c : Cut (TG)) (v : TV) :
    0 < (c.profile v).1 ↔ v ∈ c.selectedEndpoints := by
  refine ⟨fun h ↦ ?_, c.selectedEndpoints_profile_pos v⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  exact (c.mem_selectedEndpoints v).mpr ⟨w, Cut.mem_selectedAt.mp hw⟩

omit [Fact (2 < L)] in
theorem cbArm_selected_image (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    (cbArmSelected c a (checkerboardSevenBlack hEven phase)).image Subtype.val = spectators c x := by
  intro a
  ext v
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    have hne : w.val ≠ x := fun h ↦ w.property.2 (Finset.mem_insert.mpr (Or.inl h))
    exact Finset.mem_erase.mpr ⟨hne, (cbArm_selected_iff c _).mp (Finset.mem_filter.mp hw).2⟩
  · intro h
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp h
    have hp := c.selectedEndpoints_profile_pos v hv
    have hl : v ∉ a.removed := by
      simp [a, Cut.eraseRoot, hne, c.root_not_removed v hp]
    exact Finset.mem_image.mpr ⟨⟨v, cbArm_white hEven phase c hw v hv, hl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

omit [Fact (2 < L)] in
theorem cbArm_far_count (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let visible := cbArmVisible c a black x
    let selected := cbArmSelected c a black
    (selected \ visible).card =
      (c.selected.image Prod.fst).card - 1 - (visible ∩ selected).card := by
  intro a black visible selected
  have he : selected.image Subtype.val = spectators c x := cbArm_selected_image hEven phase c hw x J
  rw [Finset.card_sdiff, ← Finset.card_image_of_injective selected Subtype.val_injective, he,
    spectators, Finset.card_erase_of_mem (show x ∈ c.selected.image Prod.fst from hx)]

omit [Fact (2 < L)] in
theorem cbArm_no_arrivals (c : Cut (TG)) (x : TV) (J : Inputs c x)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val)
    (K : Finset TV) (hK : K ⊆ (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true).freshNeighbors b)
    (v : TV) (hv : ((c.freshNeighbors x).filter ((TG).Adj v)).card = 0) :
    (done.filter ((TG).Adj v)).card = 0 ∧ decide (v ∈ K) = false := by
  have hn (u : TV) (hu : u ∈ J.val) : ¬ (TG).Adj v u := by
    intro ha
    have he : u ∈ (c.freshNeighbors x).filter ((TG).Adj v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp J.property hu, ha⟩
    exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hv ▸ he)
  constructor
  · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      hn u (hd (Finset.mem_filter.mp hu).1) (Finset.mem_filter.mp hu).2)
  · exact decide_eq_false fun h ↦ hn b hb
      (((TG).mem_neighborFinset b v).mp (Finset.mem_sdiff.mp (hK h)).1).symm

def cbArmNear (c a : Cut (TG)) (black : TV → Bool) (x : TV) (done : Finset TV)
    (extra : TV → Bool) : ℚ :=
  ∏ v ∈ cbArmVisible c a black x,
    scalarFactor (decide (0 < (c.profile v.val).1))
      ((c.cutNeighbors x).filter ((TG).Adj v.val)).card
      ((c.freshNeighbors x).filter ((TG).Adj v.val)).card
      (done.filter ((TG).Adj v.val)).card (extra v.val)

def cbArmFarFactor (c a : Cut (TG)) (black : TV → Bool) (x : TV) : ℚ :=
  (889 / 1000 : ℚ) ^ ((c.selected.image Prod.fst).card - 1 -
    (cbArmVisible c a black x ∩ cbArmSelected c a black).card)

/-- For either scalar price, all the remote factors are independent of
the entering subset K and the scheduled prefix. -/
theorem cbArm_factors_split (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val)
    (K : Finset TV) (hK : K ⊆ (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true).freshNeighbors b) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmFactors c a black x done (fun v ↦ decide (v ∈ K)) =
      cbArmNear c a black x done (fun v ↦ decide (v ∈ K)) * cbArmFarFactor c a black x := by
  intro a black
  have hl (v : WhiteArmRecipients a black) :
      0 < (c.profile v.val).1 → (c.profile v.val).1 + (c.profile v.val).2 < 4 := by
    intro hv
    have hp := Finset.card_pos.mpr (hf v.val ((cbArm_selected_iff c v.val).mp hv))
    have hh := c.profile_fresh_sum v.val
    rw [torus_degree_four] at hh
    omega
  have he := recipientScalarFactor_prod
    (fun v : WhiteArmRecipients a black ↦ (c.profile v.val).1) (fun v ↦ (c.profile v.val).2)
    (fun v ↦ ((c.cutNeighbors x).filter ((TG).Adj v.val)).card)
    (fun v ↦ ((c.freshNeighbors x).filter ((TG).Adj v.val)).card)
    (fun v ↦ (done.filter ((TG).Adj v.val)).card) (fun v ↦ decide (v.val ∈ K))
    hl (fun v ↦ cbArm_no_arrivals c x J done hd b hb K hK v.val)
  have hm := cbArm_far_count hEven phase c hw x hx J
  dsimp only at hm
  unfold cbArmFarFactor
  rw [← hm]
  exact he

theorem cbArm_weighted_split (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmWeighted (a.freshNeighbors b) (fun K ↦ (cbArmFactors c a black x done (fun v ↦ decide (v ∈ K)) : ℝ)) =
      cbArmWeighted (a.freshNeighbors b) (fun K ↦ (cbArmNear c a black x done (fun v ↦ decide (v ∈ K)) : ℝ)) *
        (cbArmFarFactor c a black x : ℝ) := by
  intro a black
  rw [cbArmWeighted, cbArmWeighted, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hK' := Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2
  have he := cbArm_factors_split hEven phase c hw x hx J hf done hd b hb K hK'
  dsimp only at he
  rw [he, Rat.cast_mul]
  ring

/-- Pull the common power of .889 through the minimum of both full
scalar sums outside the exceptional singleton exit. -/
theorem cbArm_scalar_split (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val)
    (hkeep : skipWhiteEmpty c x J.val done b = false) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let W := ∏ v : WhiteArmRecipients a black,
      endpointWeight false (c.profile v.val).1 (c.profile v.val).2
    let later := ∏ v ∈ J.val \ insert b done, beta true 1 (c.profile v).2
    let near := cbArmNear c a black x done
    let fresh := a.freshNeighbors b
    cbArmScalarProduct c black x J done b =
      (∏ v ∈ done, cbArmBase a v) * (cbArmScalarRate a b * (W : ℝ)) *
        ((later : ℝ) * min (cbArmWeighted fresh fun K ↦ (near fun v ↦ decide (v ∈ K) : ℝ))
          ((near (fun _ ↦ false) : ℝ) * cbArmWeighted fresh (cbArmSource false b))) *
        (cbArmFarFactor c a black x : ℝ) := by
  intro a black W later near fresh
  have he := cbArm_factors_split hEven phase c hw x hx J hf done hd b hb ∅ (Finset.empty_subset _)
  simp only [Finset.notMem_empty, decide_false] at he
  have he' : cbArmFactors c a black x done (fun _ ↦ false) =
      near (fun _ ↦ false) * cbArmFarFactor c a black x := he
  have hf' : 0 ≤ (cbArmFarFactor c a black x : ℝ) := by
    unfold cbArmFarFactor
    positivity
  have ht := cbArm_weighted_split hEven phase c hw x hx J hf done hd b hb
  dsimp only at ht
  unfold cbArmScalarProduct
  simp only [whiteScalarPrice, hkeep, Bool.false_eq_true, ite_false]
  unfold cbArmFactors at ht he'
  rw [ht, he', Rat.cast_mul, mul_right_comm (near (fun _ ↦ false) : ℝ)]
  rw [← min_mul_of_nonneg _ _ hf']
  simp only [mul_assoc]
  rfl

end PEPSProofs.ReadoutBorn
