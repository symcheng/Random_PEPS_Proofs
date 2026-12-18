import PEPSProofs.CheckerboardCurveOrdinary
import PEPSProofs.CheckerboardScaledProbe

/-! Empty-spectator estimate in fd:eq:checker6emptysite with the actual
row counts. The measured case retains one block of the same Gaussian
sample used for the full denominator. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)
open CheckerboardStar (spectators unconditionedPrice)

variable {D p a o : ℕ} [NeZero D]

theorem curve_factor :
    (a : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ o / ((↑(a * D ^ o) : ℝ) ^ 2 - 1) =
      (rowFactor D o (a * D ^ o) : ℝ) := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  unfold rowFactor
  push_cast
  congr 1
  field_simp

theorem curve_fine_bound {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {S Δ : Matrix I I ℂ}
    (ho : 0 < o) (hk : 4 < a * D ^ o) (hS : S.IsHermitian) (hΔ : Δ.IsHermitian)
    (g : Ω → Sample (Fin (a * D ^ o) × I)) (r : Ω → ℝ)
    (h : let q := fun z ↦ cbCurveRows S Δ (g z) / r z
         Integrable q μ ∧ (∫ z, q z ∂μ) ≤ (unconditionedPrice (a * D ^ o) n : ℝ) * ‖Δ‖ ^ 2) :
    let f := fun z ↦ cbCurveFine a o S Δ (g z) / r z
    let k := a * D ^ o
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤
      ((rowFactor D o k * unconditionedPrice k n : ℚ) : ℝ) * ‖Δ‖ ^ 2 := by
  intro f k
  have hw : 0 ≤ (rowFactor D o k : ℝ) := by
    unfold k
    rw [← curve_factor]
    have hl : (1 : ℝ) < ↑(a * D ^ o) := by exact_mod_cast (by omega : 1 < a * D ^ o)
    exact div_nonneg (by positivity) (by nlinarith)
  have he : f = fun z ↦ (rowFactor D o k : ℝ) * (cbCurveRows S Δ (g z) / r z) := by
    funext z
    unfold f k
    rw [cbCurve_fine ho (by omega) hS hΔ, curve_factor, mul_div_assoc]
  rw [he, integral_const_mul, Rat.cast_mul, mul_assoc]
  exact ⟨h.1.const_mul _, mul_le_mul_of_nonneg_left h.2 hw⟩

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

theorem curve_measured (j : Fin p) (ho : 0 < (c.profile x).1) (hk : 4 < RowsAt c x D) :
    let k := RowsAt c x D
    cbCurveSiteEstimate c x hx U (d := D) (a := D ^ (c.profile x).2)
      (checkerboardSliceSample c x hx j)
      ((rowFactor D (c.profile x).1 k * unconditionedPrice k (p * k) : ℚ) : ℝ) := by
  classical
  intro k z S Δ hF hf hS hs hΔ hδ
  let F := cbWardFull c x hx U z
  obtain ⟨R, hR, hj, hr⟩ := coupled_root c x hx j
    ((c.fullDeletion x).cutState (gaussianGraphRows z) U)
  have hb := cbCurve_block_price j hk hF hf hS hs hΔ hδ
  dsimp only at hb
  rw [Matrix.transpose_transpose] at hb
  refine curve_fine_bound (n := p * k) ho hk hS.isHermitian hΔ
    (checkerboardSliceSample c x hx j)
    (fun u ↦ cbCurveRead Fᵀ (checkerboardFullSample c x hx u)) ?_
  have he (u) : cbCurveRead Fᵀ (checkerboardFullSample c x hx u) = closedTracedProbe F (R u) := by
    rw [cbCurveRead, cbCurve_probe, Matrix.transpose_transpose]
    exact hr u
  simp only [hj, he]
  exact cbCurve_pull_mean hR
    (f := fun g ↦ cbCurveRows S Δ (closedRowBlock j g) / closedTracedProbe F g) hb

theorem curve_full (ho : 0 < (c.profile x).1) (hk : 4 < (p * D ^ (c.profile x).2) * D ^ (c.profile x).1) :
    let a := p * D ^ (c.profile x).2
    let k := a * D ^ (c.profile x).1
    cbCurveSiteEstimate c x hx U (d := D) (p := p) (a := a)
      (checkerboardFullSample c x hx)
      ((rowFactor D (c.profile x).1 k * unconditionedPrice k k : ℚ) : ℝ) := by
  classical
  intro a k z S Δ hF hf hS hs hΔ hδ
  let F := (cbWardFull c x hx U z)ᵀ
  refine curve_fine_bound (n := k) ho hk hS.isHermitian hΔ
    (checkerboardFullSample c x hx)
    (fun u ↦ cbCurveRead F (checkerboardFullSample c x hx u)) ?_
  exact cbCurve_pull_mean (checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx)
    (f := fun g ↦ cbCurveRows S Δ g / cbCurveRead F g)
    (cbCurve_full_price hk hF hf hS hs hΔ hδ)

/-- fd:eq:checker6emptysite before rounding any price. No singleton
or measurement restriction is needed when the retained row count exceeds four. -/
theorem curve_square (hD : 5 ≤ D) (hp : 2 ≤ p)
    (ho : 0 < (c.profile x).1) (hu : x ∈ U) (hb : x ∈ B) (hs : spectators c x = ∅) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := (if x ∈ H then 1 else p) * D ^ (o + t)
    let k₀ := p * D ^ (o + t)
    checkerboardCutMean D c H U B p ≤
      ((rowFactor D o k * unconditionedPrice k k₀ : ℚ) : ℝ) *
        checkerboardInputMean D c x hx H U B p true := by
  let _ : NeZero p := ⟨by omega⟩
  have hk : 4 < RowsAt c x D := by
    have h : D ≤ D ^ (c.profile x).1 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ D) ho
    exact (show 4 < D ^ (c.profile x).1 by omega).trans_le
      (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos D) _))
  dsimp only
  rw [← checkerboard_local_mean_total hp c x hx H U B hu hb,
    checkerboard_input_mean_no_spectators hp c x hx hs, add_comm (c.profile x).1, pow_add]
  refine cbCurve_local_of_bound_rows c x hx H U B hp hu hb ?_
  intro s hi
  unfold cbWardMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ (cbCurve_ordinary_bound c x hx H U B hp hs hu hb hi h ?_).2
  constructor
  · intro hm
    rw [ite_eq_left hm, one_mul]
    exact curve_measured c x hx U (h ⟨x, hm⟩) ho hk
  intro hm
  rw [ite_eq_right hm, ← mul_assoc]
  apply curve_full c x hx U ho
  rw [mul_assoc]
  exact hk.trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < p))

end PEPSProofs.ReadoutBorn.CheckerboardScale
