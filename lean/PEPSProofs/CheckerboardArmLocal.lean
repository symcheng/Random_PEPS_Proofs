import PEPSProofs.CheckerboardArmVisible

/-! The common spectator weight factors out of every arm layer and every branch. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def cbArmLocalScalar (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (done : Finset TV) (b : TV) : ℝ :=
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  let near := cbArmNear c a black x done
  let fresh := a.freshNeighbors b
  let coeff := (∏ v ∈ done, cbArmBase a v) * cbArmScalarRate a b
  if skipWhiteEmpty c x J.val done b then
    let omitted := cbArmOmitWeight c a black x done
    coeff * min (cbArmWeighted fresh fun K ↦
      ((near (fun v ↦ decide (v ∈ K)) - omitted * cbArmLowerWeight c x done K : ℚ) : ℝ))
      (cbArmWeighted fresh fun K ↦
        (near (fun _ ↦ false) : ℝ) * cbArmSource false b K -
          (omitted : ℝ) * cbArmSource false b K)
  else
    let later := ∏ v ∈ J.val \ insert b done, beta true 1 (c.profile v).2
    coeff * ((later : ℝ) * min (cbArmWeighted fresh fun K ↦ (near fun v ↦ decide (v ∈ K) : ℝ))
      ((near (fun _ ↦ false) : ℝ) * cbArmWeighted fresh (cbArmSource false b))) *
      (cbArmFarFactor c a black x : ℝ)

theorem cbArm_local_scalar (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (done : Finset TV) (hd : done ⊆ J.val) (b : TV) (hb : b ∈ J.val) :
    let black := checkerboardSevenBlack hEven phase
    cbArmScalarProduct c black x J done b =
      (cbArmSpectatorWeight c x : ℝ) * cbArmLocalScalar c black x J done b := by
  intro black
  unfold cbArmLocalScalar
  split
  · rename_i h
    obtain ⟨hs, hl⟩ := of_decide_eq_true h
    have hw' : cbArmSpectatorWeight c x = 1 := by rw [cbArmSpectatorWeight, hs, Finset.prod_empty]
    rw [hw', Rat.cast_one, one_mul]
    exact cbArm_singleton_scalar_split hEven phase c hw x hx J hf done hd b hb hs hl
  · rename_i h
    have he := cbArm_scalar_split hEven phase c hw x hx J hf done hd b hb (Bool.eq_false_iff.mpr h)
    have hW := cbArm_spectator_weight hEven phase c hw x J
    dsimp only at he hW ⊢
    rw [he, hW]
    ring

def cbArmLocalLayer (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (i : Fin J.val.card) :=
  let done := ArmContinuation.scheduledDone J.val pick i.val ∅
  cbArmLocalScalar c black x J done (pick (J.val \ done) (cbArm_schedule_live J.val pick i)).val

theorem cbArm_local_layer (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (i : Fin J.val.card) :
    let black := checkerboardSevenBlack hEven phase
    cbArmLayer c black x J pick i =
      (cbArmSpectatorWeight c x : ℝ) * cbArmLocalLayer c black x J pick i := by
  intro black
  let done := ArmContinuation.scheduledDone J.val pick i.val ∅
  let b := pick (J.val \ done) (cbArm_schedule_live J.val pick i)
  exact cbArm_local_scalar hEven phase c hw x hx J hf done
    (ArmContinuation.scheduledDone_subset _ _ _ _ (Finset.empty_subset _)) b.val
    (Finset.mem_sdiff.mp b.property).1

theorem cbArm_spectator_pos (c : Cut (TG)) (x : TV) : 0 < (cbArmSpectatorWeight c x : ℝ) := by
  apply Rat.cast_pos.mpr
  refine Finset.prod_pos fun v _ ↦ white_endpointWeight_pos ?_
  have h := c.profile_fresh_sum v
  rw [torus_degree_four] at h
  omega

theorem cbArm_normalize {n : ℕ} {w m m' : ℝ} (hw : 0 ≤ w)
    (hm : m ≤ w * m') (s t : Fin n → ℝ) (hs : ∀ i, s i = w * t i) :
    (Real.sqrt m + ∑ i, Real.sqrt (s i)) ^ 2 ≤
      w * (Real.sqrt m' + ∑ i, Real.sqrt (t i)) ^ 2 := by
  have he : (∑ i, Real.sqrt (s i)) = Real.sqrt w * ∑ i, Real.sqrt (t i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i, Real.sqrt_mul hw]
  rw [he]
  calc
    _ ≤ (Real.sqrt (w * m') + Real.sqrt w * ∑ i, Real.sqrt (t i)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))) (add_le_add_left (Real.sqrt_le_sqrt hm) _) _
    _ = _ := by rw [Real.sqrt_mul hw, ← mul_add, mul_pow, Real.sq_sqrt hw]

def cbArmLocalPrice (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) :=
  (Real.sqrt (cbArmLocalMatrix c black x J pick) +
    ∑ i, Real.sqrt (cbArmLocalLayer c black x J pick i)) ^ 2

theorem cbArm_local_price (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hf : ∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) :
    let black := checkerboardSevenBlack hEven phase
    cbArmPrice c black x J pick ≤
      (cbArmSpectatorWeight c x : ℝ) * cbArmLocalPrice c black x J pick := by
  intro black
  exact cbArm_normalize (cbArm_spectator_pos c x).le
    (cbArm_local_matrix hEven phase c hw x hx J (hf x hx) pick)
    _ _ (cbArm_local_layer hEven phase c hw x hx J hf pick)

end PEPSProofs.ReadoutBorn
