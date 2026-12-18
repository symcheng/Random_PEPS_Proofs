import PEPSProofs.CheckerboardArmScalar
import PEPSProofs.CheckerboardArmSingleton

/-! White-generation bounds reduced to products on the actual recipient sets. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def cbArmMatrixPrice (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) : ℝ :=
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let base := cbArmProduct c black x J.val (Finset.mem_powerset.mp J.property)
  if spectators c x = ∅ then
    let done := ArmContinuation.scheduledDone J.val pick (J.val.card - 1) ∅
    base - (∏ v : ↥J.val, cbArmBase a v.val / (6 : ℝ) ^ (a.freshNeighbors v.val).card) +
      (∏ v : ↥done, cbArmBase a v.val / (6 : ℝ) ^ (a.freshNeighbors v.val).card) *
        ∑ b ∈ J.val \ done, cbArmExtra a b * cbArmWeighted (a.freshNeighbors b) (cbArmWhiteWeight c done)
  else base

def cbArmPrice (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) : ℝ :=
  (Real.sqrt (cbArmMatrixPrice c black x J pick) +
    ∑ i, Real.sqrt (cbArmLayer c black x J pick i)) ^ 2

theorem cbArm_matrix_price (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hne : spectators c x = ∅ → J.val ≠ ∅) :
    let black := checkerboardSevenBlack hEven phase
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let h := cbArm_branch hEven phase c hw x hx J
    let cost := cbArmCost R B d J.val.card
    let hn := cbArm_cost_nonneg R B d J.val.card
    cbArmMatrixTotal h.1 h.2.1 pick black cost hn J.val.card (ArmContinuation.initial a J.val) ≤
      cbArmMatrixPrice c black x J pick := by
  intro black a h cost hn
  unfold cbArmMatrixPrice
  split
  · rename_i hs
    obtain ⟨b, hb, hu⟩ := cbArm_torus_singleton hEven phase R B d c hw x hx J pick hd hstop hs (hne hs)
    dsimp only
    rw [hb, Finset.sum_singleton]
    exact hu
  · rename_i hs
    exact cbArm_torus_old hEven phase R B d c hw x hx J pick hd hstop hs

theorem cbArm_price (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) :
    cbArmBranchPrice hEven phase R B d c hw x hx J pick ≤
      cbArmPrice c (checkerboardSevenBlack hEven phase) x J pick := by
  by_cases he : spectators c x = ∅ ∧ J.val = ∅
  · rw [cbArm_singleton_empty hEven phase R B d c hw x hx J pick he.1 he.2]
    exact sq_nonneg _
  unfold cbArmBranchPrice cbArmPrice cbArmTreePrice
  refine pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦
    Real.sqrt_nonneg _)) (add_le_add (Real.sqrt_le_sqrt ?_) (Finset.sum_le_sum fun i _ ↦
      Real.sqrt_le_sqrt ?_)) _
  · exact cbArm_matrix_price hEven phase R B d c hw x hx J pick hd hstop (fun hs hj ↦ he ⟨hs, hj⟩)
  · exact cbArm_torus_scalar hEven phase R B d c hw x hx J pick hd hstop hstar i

def cbWhiteProductPrice (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r) : ℝ :=
  cbWhiteCharge c x
    (∑ J : Inputs c x, cbArmPrice c black x J (pick J) / (inputDivisor c x J : ℝ))
    (cbWardSpectatorFactor c black x * cbArmWeighted (c.freshNeighbors x) (cbArmSource true x))

/-- Real child errors are eliminated using just the two smaller-distance
hypotheses. The remaining product comparison is independent of the tensor
history, measurement region and distance. -/
theorem cbWhite_product_bound (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints)
    (pick : Inputs c x → ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (hR : R.HasUpdate B (checkerboardSevenBlack hEven phase))
    (hf : (c.freshNeighbors x).Nonempty) :
    (99999 / 100000 : ℝ) ^ 4 * cbArmError R B d c ≤
      cbWhiteProductPrice c (checkerboardSevenBlack hEven phase) x pick := by
  refine (cbWhite_torus hEven phase R B d c hw x hx pick hR hd hf).trans ?_
  have hp := c.selectedEndpoints_profile_pos x hx
  have ht : (c.profile x).1 + (c.profile x).2 < 4 := by
    have hsum := c.profile_fresh_sum x
    rw [torus_degree_four] at hsum
    have hne := Finset.card_pos.mpr hf
    omega
  refine cbWhite_mono c x hp ht ((cbWhite_input_nonneg R B d c x true).trans
    (cbWhite_matrix_bound hEven phase R B d c hw x hx pick hR hd))
    (mul_nonneg (cbWard_spectator_nonneg _ _ _) (cbWhite_input_nonneg R B d c x false))
    ?_ (cbWhite_scalar_source hEven phase R B d c hw x hx hd hstar)
  exact Finset.sum_le_sum fun J _ ↦ div_le_div_of_nonneg_right
    (cbArm_price hEven phase R B d c hw x hx J (pick J) hd hstop hstar) (by positivity)

end PEPSProofs.ReadoutBorn
