import PEPSProofs.CheckerboardLayoutWhite

/-! Transport both scalar estimates before taking their minimum. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

local notation "Pt" => ℤ × ℤ

def cbExitMin (c a : Cut (TG)) (black : TV → Bool) (x : TV) (done : Finset TV)
    (y : TV) (skip : Bool) : ℝ :=
  let near := cbArmNear c a black x done
  let fresh := a.freshNeighbors y
  let omitted := cbArmOmitWeight c a black x done
  if skip then
    min (cbArmWeighted fresh fun K ↦
      ((near (fun v ↦ decide (v ∈ K)) - omitted * cbArmLowerWeight c x done K : ℚ) : ℝ))
      (cbArmWeighted fresh fun K ↦
        (near (fun _ ↦ false) : ℝ) * cbArmSource false y K - (omitted : ℝ) * cbArmSource false y K)
  else
    min (cbArmWeighted fresh fun K ↦ (near (fun v ↦ decide (v ∈ K)) : ℝ))
      ((near (fun _ ↦ false) : ℝ) * cbArmWeighted fresh (cbArmSource false y))

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbExit_weighted_mul (r : ℝ) (fresh : Finset TV) (g : Finset TV → ℝ) :
    r * cbArmWeighted fresh g = cbArmWeighted fresh (fun K ↦ r * g K) := by
  simp only [cbArmWeighted, Finset.mul_sum, mul_div_assoc]

theorem cbExit_min (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset)
    (b : Pt) (hb : b ∈ (activeCase i).2) (skip : Bool) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    let children := cbChildren outer b
    cbExitMin c a black x (prior.toFinset.image (starTorusChart x turns))
      (starTorusChart x turns b) skip =
      min (cbChildWeighted children (cbActual outer prior skip) : ℝ)
        (cbChildWeighted children (cbStars outer b prior skip) : ℝ) := by
  intro a black outer children
  have hnear := cbChild_placed hL hEven phase c hw x hx i turns ha J prior hprior b
  have hidle := cbChild_idle hL hEven phase c hw x hx i turns ha J prior hprior
  have homit := cbTable_omit hL hEven phase c hw x hx i turns ha J prior hprior
  have hseed := cbChild_seed c x i turns b hb
  have hlower := cbChild_lower hL c x i turns ha prior hprior b
  unfold cbExitMin
  cases skip
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [cbExit_weighted_mul]
    apply congrArg₂ min
    · refine cbChild_weighted hL c x i turns ha J b hb _ _ ?_
      intro ys hy _
      exact congrArg Rat.cast (hnear ys hy)
    · refine cbChild_weighted hL c x i turns ha J b hb _ _ ?_
      intro ys hy hn
      rw [hseed ys hy hn, hidle, mul_comm]
      exact (Rat.cast_mul _ _).symm
  · dsimp only [↓reduceIte]
    apply congrArg₂ min
    · refine cbChild_weighted hL c x i turns ha J b hb _ _ ?_
      intro ys hy _
      rw [hnear ys hy, homit, hlower ys hy]
      rfl
    · refine cbChild_weighted hL c x i turns ha J b hb _ _ ?_
      intro ys hy hn
      rw [hseed ys hy hn, hidle, homit, mul_comm]
      simp only [cbStars, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, outer]

omit [Fact (2 < L)] in
theorem cbExit_scalar (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (done : Finset TV) (y : TV) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let skip := skipWhiteEmpty c x J.val done y
    let coeff := (∏ v ∈ done, cbArmBase a v) * cbArmScalarRate a y
    let val := cbExitMin c a black x done y skip
    let later := ∏ v ∈ J.val \ insert y done, beta true 1 (c.profile v).2
    cbArmLocalScalar c black x J done y =
      if skip then coeff * val
      else coeff * ((later : ℝ) * val) * (cbArmFarFactor c a black x : ℝ) := by
  dsimp only [cbArmLocalScalar, cbExitMin]
  split <;> rfl

end PEPSProofs.ReadoutBorn
