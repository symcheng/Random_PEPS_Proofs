import PEPSProofs.TorusGaussianPrefix
import PEPSProofs.TorusGuardBox
import PEPSProofs.TorusPrefixCost

/-! Counted prefix estimator for `thm:A` on a square torus whose four incident bonds are distinct. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs

open TorusArithmetic

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

theorem local_support_with_root (i : Fin (L * L)) (r : ℕ) :
    insert ((rowMajorIndex L).symm i) (localRowMajorPrefix i r) ⊆
      torusPrefixBall ((rowMajorIndex L).symm i) r := by
  intro v hv
  rcases Finset.mem_insert.mp hv with h | h
  · subst v
    simp [torusPrefixBall]
  · exact (Finset.mem_inter.mp h).2

private noncomputable def guardedArithmetic (A : SquareTorusRows L D p)
    {r : ℕ} (hL : 2 * r + 3 ≤ L) (root : TorusVertex L L)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  let target : TorusVertex (2 * r + 3) (2 * r + 3) := (0, 0)
  let S := torusOffsetSupport target (torusSupportOffsets root r U)
  let B := (guardedTorusSupportIso hL root target U hU).transportRows A
  exact torusActivityContraction B S

private theorem run_guardedArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    {r : ℕ} (hL : 2 * r + 3 ≤ L) (root : TorusVertex L L)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) :
    (guardedArithmetic A hL root U hU).run =
      (partialContraction A U, Multiplicative.ofAdd (torusActivityCount (2 * r + 3) D p)) := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  rw [guardedArithmetic, run_torusActivityContraction,
    ← partialContraction_eq_guarded_torus hL hD root (0, 0) A U hU]

theorem guarded_side_le {L r : ℕ} (hr : 0 < r) (hlocal : useLocalPrefix L r = true) :
    2 * r + 3 ≤ L := by
  have : 4 * r < L := by simpa [useLocalPrefix] using hlocal
  omega

private noncomputable def torusLocalRatioArithmetic (A : SquareTorusRows L D p)
    {r : ℕ} (hr : 0 < r) (hlocal : useLocalPrefix L r = true) (i : Fin (L * L)) : Arithmetic ℝ :=
  let hL := guarded_side_le hr hlocal
  let v := (rowMajorIndex L).symm i
  let U := localRowMajorPrefix i r
  countedRatio (guardedArithmetic A hL v (insert v U) (local_support_with_root i r))
    (guardedArithmetic A hL v U (fun _ hv ↦ (Finset.mem_inter.mp hv).2))

private theorem run_torusLocalRatioArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    {r : ℕ} (hr : 0 < r) (hlocal : useLocalPrefix L r = true) (i : Fin (L * L)) :
    (torusLocalRatioArithmetic A hr hlocal i).run =
      (torusLocalRatio A i r, Multiplicative.ofAdd (2 * torusActivityCount (2 * r + 3) D p + 1)) := by
  let hL := guarded_side_le hr hlocal
  let v := (rowMajorIndex L).symm i
  let U := localRowMajorPrefix i r
  have hnum := run_guardedArithmetic A hD hL v (insert v U) (local_support_with_root i r)
  have hden := run_guardedArithmetic A hD hL v U (fun _ hv ↦ (Finset.mem_inter.mp hv).2)
  simpa only [torusLocalRatioArithmetic, torusLocalRatio, torusReadout, v, U, two_mul] using
    run_countedRatio _ _ _ _ _ _ hnum hden

variable [Fact (2 < L)]

/-- The branch and retained sites are deterministic functions of the radius
and torus coordinates. -/
noncomputable def torusPrefixArithmetic (A : SquareTorusRows L D p) {r : ℕ} (hr : 0 < r) : Arithmetic ℝ :=
  torusEstimateArithmetic A r fun i ↦
    if hs : useLocalPrefix L r = true then torusLocalRatioArithmetic A hr hs i else pure 0

/-- The estimator can be implemented by two counted contractions per local
ratio and one full torus contraction in the fallback branch. -/
theorem run_torusPrefixArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    {r : ℕ} (hr : 0 < r) : (torusPrefixArithmetic A hr).run =
      (torusPrefixEstimate A r, Multiplicative.ofAdd
        (torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1))) := by
  refine run_torusEstimateArithmetic A r _ _ ?_
  intro hs i
  simpa only [dite_eq_left hs] using run_torusLocalRatioArithmetic A hD hr hs i

end PEPSProofs
