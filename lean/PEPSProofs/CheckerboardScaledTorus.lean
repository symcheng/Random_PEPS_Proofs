import PEPSProofs.CheckerboardScaledLocal
import PEPSProofs.CheckerboardScaledRotation
import PEPSProofs.CheckerboardSixSampling

/-! Feed the normalized cut means into the verified six-dimensional layout
and distance induction. All analytic estimates use the original Gaussian
law. The eight isolated-star tables are shared with the six-dimensional case. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open TNLean.PEPS (TorusVertex torusGraph)
open FrontierFive (Cut)
open CheckerboardStar (Inputs PlanarDeletionKind IsolatedStarWitness startingHaarBound
  detached discountedDeletionCharge starTorusWitnessChild starTorusWhiteComparison
  starTorus_margin_decay spectators)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def arm (D p : ℕ) [NeZero D] [NeZero p] (black : TV → Bool) (H B : Finset TV) :
    CBArmData L where
  raw := normalized (mean D p H Finset.univ B) black
  nonneg c := div_nonneg (mean_nonneg c H Finset.univ B) (scale_pos c black).le
  empty c hc := by
    unfold normalized mean
    rw [checkerboardCutMean_empty (NeZero.ne D) c H Finset.univ B hc, zero_div]

theorem arm_start [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hp : 3 ≤ p) {black : TV → Bool} {H B : Finset TV}
    (hH : ∀ v ∈ H, black v = true)
    (c : Cut (TG)) {k : ℕ} (hk : c.FrontierWithin B k) :
    (arm D p black H B).raw c ≤ startingHaarBound c black := by
  have hu : c.selectedEndpoints ⊆ B := fun v hv ↦
    hk.root_mem (c.selectedEndpoints_profile_pos v hv)
  apply (div_le_iff₀ (scale_pos c black)).mpr
  rw [mul_comm]
  exact (start_mean hD hp c black H hH B hu).trans
    (starting_bound c black hD hp (fun v ↦ (torus_degree_four v).le))

theorem arm_detached [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hp : 3 ≤ p) {black : TV → Bool} {H B : Finset TV}
    (hH : ∀ v ∈ H, black v = true)
    (c : Cut (TG)) (x : TV) (hx : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hf : c.freshNeighbors x = ∅) :
    (arm D p black H B).raw c ≤ (detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
      (arm D p black H B).raw (c.fullDeletion x) := by
  let v : c.AugmentedSite c.selectedEndpoints :=
    ⟨⟨x, c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx)⟩, hx⟩
  let A : ℝ := detached (black x) (c.profile x).1 (c.profile x).2
  let F := mean D p H Finset.univ B
  have hA : 0 ≤ A := by
    simpa [A, cbGenerationUpdate, hf] using
      cbGeneration_update_nonneg c black x hx (torus_degree_four x) (fun _ ↦ 1) (by simp)
  have hn : 0 ≤ F (c.fullDeletion x) := mean_nonneg _ _ _ _
  have hd := detached_bound c black hD hp v (torus_degree_four x) hf
  have hs := detached_child c black x hx hf
  change F c / scale c black ≤ A * (F (c.fullDeletion x) / scale (c.fullDeletion x) black)
  rw [← mul_div_assoc, div_le_div_iff₀ (scale_pos _ _) (scale_pos _ _)]
  calc
    _ ≤ (25 / 28 * (leg (black x) : ℝ) ^ (c.profile x).1 * A * F (c.fullDeletion x)) *
        scale (c.fullDeletion x) black :=
      mul_le_mul_of_nonneg_right ((isolated_mean hD hp c black x hx hf H hH B hb).trans
        (mul_le_mul_of_nonneg_right hd hn)) (scale_pos _ _).le
    _ = A * F (c.fullDeletion x) *
        (25 / 28 * (leg (black x) : ℝ) ^ (c.profile x).1 * scale (c.fullDeletion x) black) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hA hn)

theorem arm_update [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    {hD : 7 ≤ D} {hp : 3 ≤ p} {black : TV → Bool} {H B : Finset TV}
    (hD' : D ≤ 12)
    (hc : ∀ {v w}, (TG).Adj v w → black v ≠ black w)
    (hH : ∀ v ∈ H, black v = true) :
    (arm D p black H B).HasUpdate B black := by
  intro c x hx k hm
  have ho := c.selectedEndpoints_profile_pos x hx
  have hb := hm.root_mem ho
  unfold cbGenerationUpdate
  split
  next hf => exact arm_detached hD hp hH c x hx hb hf
  next hf =>
    have hall : ∀ e ∈ c.selected, e.1 ∈ B := fun e he ↦
      (Cut.frontierWithin_iff c B (k + 1)).mp hm e he e.1 (by simp)
    have nh := Finset.nonempty_iff_ne_empty.mpr hf
    exact (fresh_updates hD hD' hp c black x (c.root_not_removed x ho) hx H Finset.univ B
      hc hH (Finset.subset_univ _) (Finset.image_subset_iff.mpr hall) nh).2.1

theorem local_step [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    {hD : 7 ≤ D} {hp : 3 ≤ p} {black : TV → Bool} {H B : Finset TV}
    (hD' : D ≤ 12)
    (hc : ∀ {v w}, (TG).Adj v w → black v ≠ black w)
    (hH : ∀ v ∈ H, black v = true)
    (c : Cut (TG)) (x : TV) (kind : PlanarDeletionKind)
    (hx : x ∈ c.selectedEndpoints) (hb : x ∈ B) (_hf : c.freshNeighbors x ⊆ B)
    (hs : ∀ e ∈ c.selected, e.1 ∈ B)
    (hk : match kind with
     | .detached => c.freshNeighbors x = ∅
     | .signed => (c.freshNeighbors x).Nonempty ∧ spectators c x = ∅
     | .mixed => (c.freshNeighbors x).Nonempty) :
    let raw := (arm D p black H B).raw
    raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x kind
      (fun J ↦ raw (starTorusWitnessChild c x J true))
      (fun J ↦ raw (starTorusWitnessChild c x J false)) := by
  intro raw
  have he (J : Inputs c x) (keep : Bool) :
      c.child x J.val keep = starTorusWitnessChild c x J keep :=
    c.child_eq_eraseRoot x J.val (Finset.mem_powerset.mp J.property) keep
  have step (nh : (c.freshNeighbors x).Nonempty) :=
    fresh_updates hD hD' hp c black x (c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx))
      hx H Finset.univ B hc hH (Finset.subset_univ _) (Finset.image_subset_iff.mpr hs) nh
  unfold discountedDeletionCharge
  rw [mul_div_cancel₀ _ (by norm_num : (99999 / 100000 : ℝ) ≠ 0)]
  cases kind with
  | detached =>
    have hd : c.fullDeletion x =
        starTorusWitnessChild c x ⟨∅, Finset.empty_mem_powerset _⟩ true :=
      (congrArg (fun J ↦ c.child x J true) hk).trans
        (c.child_eq_eraseRoot x ∅ (Finset.empty_subset _) true)
    have ht := arm_detached hD hp hH c x hx hb hk
    rw [hd] at ht
    exact ht
  | signed =>
    have ht := (step hk.1).2.2 hk.2
    simp only [X, normalizedInput] at ht
    simp_rw [he] at ht
    exact ht
  | mixed =>
    have ht := (step hk).1
    simp only [X, Y, mix, normalizedInput] at ht
    simp_rw [he] at ht
    exact ht

theorem all_white_le_arm {D p : ℕ} [NeZero D] [NeZero p] (black : TV → Bool)
    (H B : Finset TV) (c : Cut (TG)) (hw : c.blackSelected black = ∅) :
    mean D p H Finset.univ B c ≤ (arm D p black H B).raw c := by
  apply (le_div_iff₀ (scale_pos c black)).mpr
  refine mul_le_of_le_one_right (mean_nonneg _ _ _ _) (white_le c black ?_)
  intro v hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
  apply Bool.eq_false_iff.mpr
  intro hb
  have h : e ∈ c.blackSelected black := Cut.mem_blackSelected.mpr ⟨he, hb⟩
  rw [hw] at h
  exact Finset.notMem_empty _ h

theorem arm_white [Fact (2 < L)] (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (R : CBArmData L) (B : Finset TV) (h : R.HasUpdate B (checkerboardSevenBlack hEven phase)) :
    starTorusWhiteComparison (checkerboardSevenBlack hEven phase)
      (CheckerboardStar.checkerboardMarginNormalizedError B 512 R.raw) := by
  intro d hd ih a hw hf x hx c turns cost hc ha hp
  obtain ⟨pick, hprice⟩ := cbLayout_verified hL hEven phase a hw hf x hx c turns cost hc ha hp
  exact (cbWhite_layout_bound hEven phase R B d a hw x hx pick hd
    (fun j hj ↦ (ih j hj).1) (fun j hj ↦ (ih j hj).2) h hf).trans
    (mul_le_mul_of_nonneg_right hprice (cbArm_stop_nonneg hEven phase a hw x hx))

theorem projection [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hD' : D ≤ 12) (hp : 3 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (s : ℕ) (hr : checkerboardUseBall L (s + 1)) (H : Finset TV) (v : TV)
    (hH : ∀ w ∈ H, checkerboardSevenBlack hEven phase w = true)
    (hv : checkerboardSevenBlack hEven phase v = true)
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j))
    (c : Cut (TG)) (hc : c.removed = {v}) :
    checkerboardCutMean D c H Finset.univ (checkerboardBallMask v (s + 1)) p ≤
      512 * (99999 / 100000 : ℝ) ^ s := by
  have hL : 84 < L := by have := hr.1; omega
  let M := checkerboardBallMask v (s + 1)
  let A := arm D p (checkerboardSevenBlack hEven phase) H M
  have hw := checkerboard_root_all_white hEven phase hv c hc
  have hprice := checkerboard_all_white_price c _ hw
  refine (all_white_le_arm (D := D) (p := p) _ H M c hw).trans ?_
  refine (starTorus_margin_decay hL hEven phase M A.raw A.nonneg
    (fun a ha ↦ (A.empty a ha).le)
    (fun _ _ a _ ha ↦ arm_start hD hp hH a ha)
    (local_step (hD := hD) (hp := hp) hD' (checkerboardSevenBlack_adj hEven phase) hH)
    (arm_white (by omega) hEven phase A M
      (arm_update (hD := hD) (hp := hp) hD' (checkerboardSevenBlack_adj hEven phase) hH))
    hWitness s c (checkerboard_root_margin v s c hc)
    (c.blackStar_of_blackSelected_empty _ hw)).trans ?_
  exact mul_le_of_le_one_right (by positivity) hprice

/-- Both sampling guarantees follow from the same eight isolated-star tables. -/
theorem joint_of_witnesses [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hD' : D ≤ 12) (hp : 3 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hWitness : ∀ b j, Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L D p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 +
        (D : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  apply checkerboard_joint_of_successor_means (D := D) (p := p) (C := 512)
    (ρ := 99999 / 100000) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  intro s hr H v hH hv _ c hc _
  exact projection hD hD' hp hEven phase s hr H v (fun _ hw ↦ hH hw) hv hWitness c hc

end PEPSProofs.ReadoutBorn.CheckerboardScale
