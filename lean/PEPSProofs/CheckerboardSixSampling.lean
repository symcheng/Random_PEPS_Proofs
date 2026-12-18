import PEPSProofs.CheckerboardLayoutVerified
import PEPSProofs.CheckerboardRootMargin
import PEPSProofs.CheckerboardDetachedStep
import PEPSProofs.CheckerboardSignedMoment
import PEPSProofs.CheckerboardStarDistanceInduction
/-! Apply the distance induction to the true Born-weighted cut means.
Only the isolated-star witnesses remain as inputs to the final six-dimensional result. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

omit [Fact (2 < L)] in
/-- With no spectators the retained child has empty selection. -/
theorem checkerboard_detached_zero {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (c : Cut (TG)) (black : TV → Bool)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (hs : spectators c x = ∅) (H : Finset TV) (hH : ∀ v ∈ H, black v = true)
    (B : Finset TV) (hb : x ∈ B) : checkerboardCutMean 6 c H Finset.univ B p = 0 := by
  have h := checkerboard_detached_step_rows hdim c black x hx hf H hH B hb
  rw [checkerboardCutMean_empty (by decide : 6 ≠ 0) _ _ _ _
    (checkerboard_detached_empty c x hf hs), mul_zero] at h
  exact le_antisymm h (checkerboardCutMean_nonneg _ _ _ _)

omit [Fact (2 < L)] in
/-- The actual empty fresh set is the empty input of the witness recursion. -/
theorem checkerboard_detached_charge {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (c : Cut (TG)) (black : TV → Bool)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset TV) (hH : ∀ v ∈ H, black v = true) (B : Finset TV) (hb : x ∈ B) :
    let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ B p
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .detached
      (fun J ↦ raw (starTorusWitnessChild c x J true))
      (fun J ↦ raw (starTorusWitnessChild c x J false)) := by
  intro raw
  have hd : c.fullDeletion x =
      starTorusWitnessChild c x ⟨∅, Finset.empty_mem_powerset _⟩ true := by
    exact (congrArg (fun J ↦ c.child x J true) hf).trans
      (c.child_eq_eraseRoot x ∅ (Finset.empty_subset _) true)
  have h := checkerboard_detached_step_rows hdim c black x hx hf H hH B hb
  rw [hd] at h
  unfold discountedDeletionCharge
  rw [mul_div_cancel₀ _ (by norm_num : (99999 / 100000 : ℝ) ≠ 0)]
  exact h

/-- Only deletions with fresh neighbors and the white comparison remain. -/
structure CheckerboardSixSteps (region : Finset TV) (black : TV → Bool)
    (raw : Cut (TG) → ℝ) : Prop where
  signedStep : ∀ (c : Cut (TG)) (x : TV),
    x ∈ c.selected.image Prod.fst → x ∈ region → c.freshNeighbors x ⊆ region →
    (∀ e ∈ c.selected, e.1 ∈ region) →
    (c.freshNeighbors x).Nonempty → spectators c x = ∅ →
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .signed
      (fun J ↦ raw (starTorusWitnessChild c x J true))
      (fun J ↦ raw (starTorusWitnessChild c x J false))
  mixedStep : ∀ (c : Cut (TG)) (x : TV),
    x ∈ c.selected.image Prod.fst → x ∈ region → c.freshNeighbors x ⊆ region →
    (∀ e ∈ c.selected, e.1 ∈ region) →
    (c.freshNeighbors x).Nonempty →
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x .mixed
      (fun J ↦ raw (starTorusWitnessChild c x J true))
      (fun J ↦ raw (starTorusWitnessChild c x J false))
  white : starTorusWhiteComparison black (checkerboardMarginNormalizedError region 512 raw)

/-- Every one-hole projection starts on an all-white cut of price at most one. -/
theorem checkerboard_six_projection {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (s : ℕ) (hr : checkerboardUseBall L (s + 1)) (H : Finset TV) (v : TV)
    (hH : ∀ w ∈ H, checkerboardSevenBlack hEven phase w = true)
    (hv : checkerboardSevenBlack hEven phase v = true)
    (hSteps : CheckerboardSixSteps (checkerboardBallMask v (s + 1))
      (checkerboardSevenBlack hEven phase)
      (fun c ↦ checkerboardCutMean 6 c H Finset.univ (checkerboardBallMask v (s + 1)) p))
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j))
    (c : Cut (TG)) (hc : c.removed = {v}) :
    checkerboardCutMean 6 c H Finset.univ (checkerboardBallMask v (s + 1)) p ≤
      512 * (99999 / 100000 : ℝ) ^ s := by
  have hL : 84 < L := by have := hr.1; omega
  let M := checkerboardBallMask v (s + 1)
  let raw := fun a : Cut (TG) ↦ checkerboardCutMean 6 a H Finset.univ M p
  have hw := checkerboard_root_all_white hEven phase hv c hc
  have hp := checkerboard_all_white_price c _ hw
  refine (starTorus_margin_decay hL hEven phase M raw
    (fun a ↦ checkerboardCutMean_nonneg a H Finset.univ M)
    (fun a ha ↦ (checkerboardCutMean_empty (by decide : 6 ≠ 0) a H Finset.univ M ha).le)
    (fun _ _ a _ ha ↦ checkerboard_starting_haar_rows hdim a (checkerboardSevenBlack hEven phase) H hH M ha)
    (by
      intro a x kind hx hb hf hs hk
      cases kind with
      | detached => exact checkerboard_detached_charge hdim a _ x hx hk H hH M hb
      | signed => exact hSteps.signedStep a x hx hb hf hs hk.1 hk.2
      | mixed => exact hSteps.mixedStep a x hx hb hf hs hk) hSteps.white hWitness s c (checkerboard_root_margin v s c hc)
    (c.blackStar_of_blackSelected_empty _ hw)).trans ?_
  exact mul_le_of_le_one_right (by positivity) hp

/-- Conditional conclusion for both sampling protocols at D = 6 and p ≥ 2.
The estimates apply to the same physical history and the same region
for all cuts in the induction. -/
theorem checkerboard_six_joint {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hSteps : ∀ s, checkerboardUseBall L (s + 1) →
      ∀ (H : Finset TV) (v : TV), (∀ w ∈ H, checkerboardSevenBlack hEven phase w = true) →
      checkerboardSevenBlack hEven phase v = true → v ∉ H →
      CheckerboardSixSteps (checkerboardBallMask v (s + 1)) (checkerboardSevenBlack hEven phase)
        (fun c ↦ checkerboardCutMean 6 c H Finset.univ (checkerboardBallMask v (s + 1)) p))
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  apply checkerboard_joint_of_successor_means (D := 6) (p := p) (C := 512)
    (ρ := 99999 / 100000) (by decide) hdim (by norm_num) (by norm_num) (by norm_num)
  intro s hr H v hH hv hfresh c hc _
  exact checkerboard_six_projection hdim hEven phase s hr H v (fun _ hw ↦ hH hw) hv
    (hSteps s hr H v (fun _ hw ↦ hH hw) hv hfresh) hWitness c hc

/-- Convert the physical input estimates to the precise child cuts
consumed by both non-detached witness rules. -/
theorem checkerboard_six_steps_of_moments {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (black : TV → Bool) (H B : Finset TV)
    (hH : ∀ v ∈ H, black v = true)
    (hm : CheckerboardFreshMoments (TG) black H B p)
    (hw : starTorusWhiteComparison black (checkerboardMarginNormalizedError B 512
      (fun c ↦ checkerboardCutMean 6 c H Finset.univ B p))) :
    CheckerboardSixSteps B black (fun c ↦ checkerboardCutMean 6 c H Finset.univ B p) := by
  have he (c : Cut (TG)) (x : TV) (J : Inputs c x) (keep : Bool) :
      c.child x J.val keep = starTorusWitnessChild c x J keep :=
    c.child_eq_eraseRoot x J.val (Finset.mem_powerset.mp J.property) keep
  refine ⟨?_, ?_, hw⟩
  · intro c x hx hb hsub hall hf hs
    have h := checkerboard_torus_signed_rows hdim black H B hH hm c x hx hb hsub hall hf hs
    dsimp only at h
    simp_rw [he] at h
    exact h
  · intro c x hx hb hsub hall hf
    have h := checkerboard_torus_mixed_rows hdim black H B hH hm c x hx hb hsub hall hf
    dsimp only at h
    simp_rw [he] at h
    exact h

/-- Joint Born guarantee via the physical moments, with no hypothesis
on the numerical values of descendant cut means. -/
theorem checkerboard_six_joint_of_moments {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hlocal : ∀ s, checkerboardUseBall L (s + 1) →
      ∀ (H : Finset TV) (v : TV), (∀ w ∈ H, checkerboardSevenBlack hEven phase w = true) →
      checkerboardSevenBlack hEven phase v = true → v ∉ H →
      let B := checkerboardBallMask v (s + 1)
      let black := checkerboardSevenBlack hEven phase
      CheckerboardFreshMoments (TG) black H B p ∧
        starTorusWhiteComparison black (checkerboardMarginNormalizedError B 512
          (fun c ↦ checkerboardCutMean 6 c H Finset.univ B p)))
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  refine checkerboard_six_joint hdim hEven phase ?_ hWitness
  intro s hr H v hH hv hf
  obtain ⟨hm, hw⟩ := hlocal s hr H v hH hv hf
  exact checkerboard_six_steps_of_moments hdim _ H _ hH hm hw

/-- The signed and Ward bounds discharge all fresh-neighbor moments.
Only the white generation comparison and isolated-star certificates remain. -/
theorem checkerboard_six_joint_of_ward {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hwhite : ∀ s, checkerboardUseBall L (s + 1) →
      ∀ (H : Finset TV) (v : TV), (∀ w ∈ H, checkerboardSevenBlack hEven phase w = true) →
      checkerboardSevenBlack hEven phase v = true → v ∉ H →
      let B := checkerboardBallMask v (s + 1)
      let black := checkerboardSevenBlack hEven phase
      starTorusWhiteComparison black (checkerboardMarginNormalizedError B 512
        (fun c ↦ checkerboardCutMean 6 c H Finset.univ B p)))
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  refine checkerboard_six_joint_of_moments hdim hEven phase ?_ hWitness
  intro s hr H v hH hv hf
  exact ⟨cbSigned_torus_moments_rows hdim hEven phase H _ hH, hwhite s hr H v hH hv hf⟩

open CheckerboardWhiteGeneration

/-- Compare a rooted white cut with its finite price table. No distance,
measurement prefix, Gaussian integral or induction hypothesis occurs here. -/
def cbLayoutComparison (black : TV → Bool) : Prop :=
  ∀ (a : Cut (TG)), a.blackSelected black = ∅ →
    (∀ y ∈ a.selected.image Prod.fst, (a.freshNeighbors y).Nonempty) →
    ∀ x ∈ a.selected.image Prod.fst, ∀ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = a.profile x →
      a.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) →
      generationCutPrice c ((a.selected.image Prod.fst).card - 1)
        (whiteGeneration_actual_flags a x c turns) cost →
      ∃ pick : Inputs a x → ∀ r : Finset TV, r.Nonempty → ↥r,
        cbRootLayoutPrice a black x pick ≤ (cost : ℝ) / 10 ^ 13

/-- The layout estimate suffices for every smaller-distance induction step. -/
theorem cbWhite_comparison_of_layout {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2) (H B : Finset TV)
    (hH : ∀ w ∈ H, checkerboardSevenBlack hEven phase w = true)
    (layout : cbLayoutComparison (checkerboardSevenBlack hEven phase)) :
    starTorusWhiteComparison (checkerboardSevenBlack hEven phase) (cbArmError (cbArmBorn p hdim H B) B) := by
  intro d hd ih a hw hf x hx c turns cost hc ha hp
  obtain ⟨pick, hprice⟩ := layout a hw hf x hx c turns cost hc ha hp
  exact (cbWhite_layout_bound hEven phase (cbArmBorn p hdim H B) B d a hw x hx pick hd
    (fun j hj ↦ (ih j hj).1) (fun j hj ↦ (ih j hj).2)
    (cbArmBorn_update hdim hEven phase H B hH) hf).trans
    (mul_le_mul_of_nonneg_right hprice (cbArm_stop_nonneg hEven phase a hw x hx))

/-- Conditional D = 6, p ≥ 2 bound with only the combinatorial price comparison
and the isolated-star witnesses as inputs. Small tori use exact sampling. -/
theorem checkerboard_six_joint_of_layout {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hlayout : 100 ≤ L → cbLayoutComparison (checkerboardSevenBlack hEven phase))
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  refine checkerboard_six_joint_of_ward hdim hEven phase ?_ hWitness
  intro s hr H v hH _ _
  exact cbWhite_comparison_of_layout hdim hEven phase H _ hH (hlayout hr.1)

/-- The per-order estimates suffice for the table comparison. The list of
subsets, the black source sum and the final integer rounding are discharged. -/
theorem cbLayout_of_orders (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (h : cbTableOrders (checkerboardSevenBlack hEven phase)) :
    cbLayoutComparison (checkerboardSevenBlack hEven phase) := by
  exact cbTable_bound hL _ (cbTable_comparison hL hEven phase (cbTable_branches hL _ h))

/-- Conditional on the raw per-order comparison and the eight isolated
star witnesses, both sampling protocols have the stated exponential rate. -/
theorem checkerboard_six_joint_of_orders {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (horders : 100 ≤ L → cbTableOrders (checkerboardSevenBlack hEven phase))
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  exact checkerboard_six_joint_of_layout hdim hEven phase
    (fun hL ↦ cbLayout_of_orders (by omega) hEven phase (horders hL)) hWitness

theorem cbLayout_verified (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2) :
    cbLayoutComparison (checkerboardSevenBlack hEven phase) := by
  exact cbLayout_of_orders hL hEven phase (cbTable_orders hL hEven phase)

/-- For D = 6 and p ≥ 2, both sampling protocols now require only the
finite isolated-star tables. The large-torus layout comparison is proved. -/
theorem checkerboard_six_joint_of_witnesses_rows {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  exact checkerboard_six_joint_of_layout hdim hEven phase
    (fun _ ↦ cbLayout_verified (by omega) hEven phase) hWitness

theorem checkerboard_six_joint_of_witnesses (hEven : 2 ∣ L) (phase : ZMod 2)
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 2 {v | checkerboardSevenBlack hEven phase v = true}
      ((2 : ℝ) / (2 - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  simpa only [Nat.cast_ofNat] using
    checkerboard_six_joint_of_witnesses_rows (by decide : 2 ≤ 2) hEven phase hWitness

end PEPSProofs.ReadoutBorn
