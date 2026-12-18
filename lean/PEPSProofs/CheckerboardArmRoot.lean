import PEPSProofs.CheckerboardArmLocal

/-! Normalize the full scalar exit at a white root by the old spectator product. -/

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
theorem cbArm_haar_product (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbWardSpectatorFactor c black x =
      ((∏ v : WhiteArmRecipients a black, beta false (c.profile v.val).1 (c.profile v.val).2 : ℚ) : ℝ) := by
  intro a black
  have he : (cbArmSelected c a black).image Subtype.val = spectators c x :=
    cbArm_selected_image hEven phase c hw x J
  rw [cbWardSpectatorFactor, ← Rat.cast_prod, ← he, Finset.prod_image Subtype.val_injective.injOn]
  refine congrArg Rat.cast ((Finset.prod_congr rfl ?_).trans
    (Finset.prod_subset (Finset.subset_univ _) ?_))
  · intro v _
    rw [endpointHaar, show black v.val = false from v.property.1, beta_eq_star_haar]
  · intro v _ hv
    have hz : (c.profile v.val).1 = 0 := by simpa [cbArmSelected] using hv
    simp [beta, hz]

theorem cbArm_haar_bound (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbWardSpectatorFactor c black x ≤
      (cbArmSpectatorWeight c x : ℝ) * (cbArmFactors c a black x ∅ (fun _ ↦ false) : ℝ) := by
  intro a black
  have he : (∏ v : WhiteArmRecipients a black,
      endpointWeight false (c.profile v.val).1 (c.profile v.val).2) = cbArmSpectatorWeight c x :=
    cbArm_spectator_weight hEven phase c hw x J
  rw [cbArm_haar_product hEven phase c hw x J, ← he, ← Rat.cast_mul, Rat.cast_le,
    cbArmFactors, whiteScalarFactors, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v _ ↦ ?_) fun v _ ↦ ?_
  · have hh := c.profile_fresh_sum v.val
    rw [torus_degree_four] at hh
    exact (white_beta_pos (by omega)).le
  · obtain ⟨ho, hc⟩ := whiteArm_profile_range c x v.val (torus_degree_four v.val).le
    have hp : 0 < endpointWeight false (c.profile v.val).1 (c.profile v.val).2 :=
      white_endpointWeight_pos (by omega)
    rw [mul_comm, ← div_le_iff₀ hp, Finset.filter_empty, Finset.card_empty]
    simpa only [terminalSum_zero_arrivals, Bool.false_eq_true, ite_false, mul_one] using
      recipientScalarFactor_ge_terminal true (d := 0) false ho hc

def cbArmFullInputs (c : Cut (TG)) (x : TV) : Inputs c x :=
  ⟨c.freshNeighbors x, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩

def cbRootScalarRatio (c : Cut (TG)) (black : TV → Bool) (x : TV) :=
  let a := c.eraseRoot x (c.freshNeighbors x) (Finset.Subset.refl _) true
  cbArmWeighted (c.freshNeighbors x) (cbArmSource true x) *
    (cbArmNear c a black x ∅ (fun _ ↦ false) : ℝ) * (cbArmFarFactor c a black x : ℝ)

theorem cbRoot_scalar_ratio (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) :
    let black := checkerboardSevenBlack hEven phase
    cbWardSpectatorFactor c black x * cbArmWeighted (c.freshNeighbors x) (cbArmSource true x) ≤
      (cbArmSpectatorWeight c x : ℝ) * cbRootScalarRatio c black x := by
  intro black
  let J := cbArmFullInputs c x
  obtain ⟨b, hb⟩ := hf x hx
  have he := cbArm_factors_split hEven phase c hw x hx J hf ∅ (Finset.empty_subset _) b hb
    ∅ (Finset.empty_subset _)
  simp only [Finset.notMem_empty, decide_false] at he
  have hu := cbArm_haar_bound hEven phase c hw x J
  dsimp only at hu
  rw [he, Rat.cast_mul] at hu
  refine (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun K _ ↦
    div_nonneg (cbArm_source_nonneg _ _ K) (by positivity))).trans_eq ?_
  unfold cbRootScalarRatio
  dsimp only [J, cbArmFullInputs, black, cbArmWeighted]
  ring

def cbRootMatrixRatio (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) : ℝ :=
  ∑ J : Inputs c x, cbArmLocalPrice c black x J (pick J) / (inputDivisor c x J : ℝ)

theorem cbRoot_matrix_ratio (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) :
    let black := checkerboardSevenBlack hEven phase
    (∑ J : Inputs c x, cbArmPrice c black x J (pick J) / (inputDivisor c x J : ℝ)) ≤
      (cbArmSpectatorWeight c x : ℝ) * cbRootMatrixRatio c black x pick := by
  intro black
  rw [cbRootMatrixRatio, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (cbArm_local_price hEven phase c hw x hx J hf (pick J)) (by positivity)

omit [Fact (2 < L)] in
theorem cbWhite_charge_scale (c : Cut (TG)) (x : TV) (w X Y : ℝ) (hw : 0 ≤ w) :
    cbWhiteCharge c x (w * X) (w * Y) = w * cbWhiteCharge c x X Y := by
  have he : Real.sqrt (w * X * (w * Y)) = w * Real.sqrt (X * Y) := by
    rw [show w * X * (w * Y) = w ^ 2 * (X * Y) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw]
  unfold cbWhiteCharge
  split
  · ring
  · simp only [cbGenerationCharge, Bool.false_eq_true, ite_false, he]
    ring

theorem cbRoot_product_ratio (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) :
    let black := checkerboardSevenBlack hEven phase
    cbWhiteProductPrice c black x pick ≤ (cbArmSpectatorWeight c x : ℝ) *
      cbWhiteCharge c x (cbRootMatrixRatio c black x pick) (cbRootScalarRatio c black x) := by
  intro black
  have hp := c.selectedEndpoints_profile_pos x hx
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by
    have hu := c.profile_fresh_sum x
    rw [torus_degree_four] at hu
    have hne := Finset.card_pos.mpr (hf x hx)
    omega
  rw [← cbWhite_charge_scale c x _ _ _ (cbArm_spectator_pos c x).le]
  refine cbWhite_mono c x hp ht ?_ ?_ (cbRoot_matrix_ratio hEven phase c hw x hx hf pick)
    (cbRoot_scalar_ratio hEven phase c hw x hx hf)
  · exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  · exact mul_nonneg (cbWard_spectator_nonneg _ _ _)
      (Finset.sum_nonneg fun K _ ↦ div_nonneg (cbArm_source_nonneg _ _ K) (by positivity))

def cbRootLayoutPrice (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) :=
  let w := (endpointWeight false (c.profile x).1 (c.profile x).2 : ℝ)
  cbWhiteCharge c x (cbRootMatrixRatio c black x pick / w) (cbRootScalarRatio c black x / w)

theorem cbRoot_layout_price (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) :
    let black := checkerboardSevenBlack hEven phase
    cbWhiteProductPrice c black x pick ≤
      cbRootLayoutPrice c black x pick * (generalStopPrice c black : ℝ) := by
  intro black
  let w := (endpointWeight false (c.profile x).1 (c.profile x).2 : ℝ)
  have hw' : 0 < w := by
    have hu := c.profile_fresh_sum x
    rw [torus_degree_four] at hu
    exact Rat.cast_pos.mpr (white_endpointWeight_pos (by omega))
  refine (cbRoot_product_ratio hEven phase c hw x hx hf pick).trans_eq ?_
  rw [cbArm_root_price hEven phase c hw x hx, Rat.cast_mul, mul_comm _ (_ * _), mul_comm _ (cbArmSpectatorWeight c x : ℝ),
    mul_assoc]
  apply congrArg ((cbArmSpectatorWeight c x : ℝ) * ·)
  rw [cbRootLayoutPrice, ← cbWhite_charge_scale _ _ w _ _ hw'.le,
    mul_div_cancel₀ _ hw'.ne', mul_div_cancel₀ _ hw'.ne']

theorem cbArm_stop_nonneg (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) :
    0 ≤ (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  rw [cbArm_root_price hEven phase c hw x hx, Rat.cast_mul]
  exact mul_nonneg (Rat.cast_nonneg.mpr (white_endpointWeight_nonneg _ _))
    (cbArm_spectator_pos c x).le

theorem cbWhite_layout_bound (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase))
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) :
    (99999 / 100000 : ℝ) ^ 4 * cbArmError R B d c ≤
      cbRootLayoutPrice c (checkerboardSevenBlack hEven phase) x pick *
        (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  exact (cbWhite_product_bound hEven phase R B d c hw x hx pick hd hstop hstar hR (hf x hx)).trans
    (cbRoot_layout_price hEven phase c hw x hx hf pick)

end PEPSProofs.ReadoutBorn
