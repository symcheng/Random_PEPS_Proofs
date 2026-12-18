import PEPSProofs.CircuitStrip
import PEPSProofs.CircuitStripGrid

/-! A version of `thm:striplog` using arithmetic and comparisons.
The logarithm of two is a fixed scalar. No logarithm of the input or of
a quantity computed from the input is needed on this circuit. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.Circuit

open StripLog

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The all-deleted estimate fixes the center of a window containing the
true log norm with high probability. -/
private theorem fullCenter (A : SquareTorusRows L 2 2) :
    restoredLogNormEstimate A Finset.univ =
      5 * ((L * L : ℕ) : ℝ) * Real.log 2 / 2 := by
  have hc : Fintype.card (TorusVertex L L) = L * L := by
    simp only [TorusVertex, Fintype.card_prod, ZMod.card]
  rw [restoredLogNormEstimate, squareTorus_edge_card, Finset.sdiff_self,
    partialContraction_empty A (by decide), Finset.card_univ, hc, mul_one,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num
  ring

/-- One event controls both the strip estimate and clipping at the ends
of the grid. The two failure probabilities are each at most `η / 2`. -/
private theorem stripGood {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    let N := L * L
    let e := (2 / Real.log (N : ℝ) + Real.log (2 / (η / 2)) / (N : ℝ)) * N
    (gaussianGraphLaw (torusGraph L L) 2 2).real {x |
      let A := gaussianGraphRows x
      let y := Real.log (graphSquaredNorm A)
      ¬ (|(evaluateLogNorm A).run.1 - y| ≤ e ∧ -e ≤ y ∧ y ≤ 3 * (N : ℝ) * Real.log 2 + e)} ≤ η := by
  intro N e
  have hhalf : 0 < η / 2 := half_pos hη
  have hstrip := (stripLog (L := L) hhalf (by linarith)).2
  have hfull := restoredLogNormEstimate_error (G := torusGraph L L) (D := 2) (p := 2)
    (by decide) (by decide) Finset.univ hhalf
  have hcard : (Finset.univ : Finset (TorusVertex L L)).card = N := by
    simp only [Finset.card_univ, TorusVertex, Fintype.card_prod, ZMod.card, N]
  simp only [hcard, fullCenter, Nat.cast_ofNat, show (2 : ℝ) / (2 - 1) = 2 by norm_num] at hfull
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ N from Nat.mul_pos (NeZero.pos L) (NeZero.pos L)))
  have hle : Real.log (2 / (η / 2)) ≤ e := by
    unfold e
    rw [add_mul, div_mul_cancel₀ _ hN.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hl : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg hN.le (Real.log_nonneg (by norm_num))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add hstrip hfull).trans_eq (add_halves η)))
  intro x hx
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra! hb
  apply hx
  have hs := (div_le_iff₀ hN).mp hb.1
  have hf := abs_le.mp hb.2
  exact ⟨hs, by linarith only [hf, hl, hle], by linarith only [hf, hle]⟩

/-- One square, then one comparison and one addition per grid point.
The square is shared, as is the computation of its input. -/
theorem stripGridCost {Ω : Type} {Γ : Set (Wire Ω)} {k : ℕ} {g : Ω → ℝ}
    (hg : RealCost Γ k g) (N c : ℕ) :
    RealCost Γ (k + 1 + 6 * N) (fun A ↦ stripGrid N c (g A)) := by
  let Δ := Γ ∪ {fun A ↦ (g A : ℂ)}
  let z := fun A ↦ g A ^ 2
  let Λ := Δ ∪ {fun A ↦ (z A : ℂ)}
  let F (j : ℕ) (A : Ω) : ℝ :=
    if (2 : ℝ) ^ (2 * (j + 1) + c) ≤ z A then Real.log 2 else 0
  have h : RealCost Δ 0 g := wire (Or.inr rfl)
  have hz : RealCost Δ 1 z := by
    simpa only [z, sq] using real_mul h h
  have read : RealCost Λ 0 z := wire (Or.inr rfl)
  have each (j : Fin (3 * N)) : RealCost Λ 1 (F j) := by
    simpa only [F, RealCost, Complex.ofReal_re, apply_ite] using
      read.threshold ((2 : ℝ) ^ (2 * (j.val + 1) + c)) (Real.log 2) 0
  have total := sum (fun j : Fin (3 * N) ↦ fun A ↦ (F j A : ℂ)) each
  have hcost : Fintype.card (Fin (3 * N)) * (1 + 1) = 6 * N := by
    rw [Fintype.card_fin]
    omega
  rw [hcost] at total
  rw [Nat.add_assoc]
  apply hg.seq
  apply hz.seq
  simpa only [RealCost, stripGrid, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum, F, z]
    using total

/-- A comparison-and-arithmetic form of `thm:striplog`. One circuit works
for all failure probabilities. Its only logarithmic grid spacing is the
input-independent scalar `log 2`. The original strip bound with two
unit-cost logarithms is `StripLog.stripLog` with `stripLogEval`. -/
theorem stripArithmetic :
    let N := L * L
    ∃ E : SquareTorusRows L 2 2 → ℝ,
      RealCost rows (2506 * N ^ 9) E ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        (gaussianGraphLaw (torusGraph L L) 2 2).real {x |
          |E (gaussianGraphRows x) - Real.log (graphSquaredNorm (gaussianGraphRows x))| / (N : ℝ) >
            2 / Real.log (N : ℝ) + Real.log (8 / η) / (N : ℝ)} ≤ η := by
  intro N
  let c := (separatorSites L (logarithmicWidth L)).card
  obtain ⟨k, g, hcount, hg, heval⟩ := stripLogEval (L := L)
  have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  refine ⟨fun A ↦ stripGrid N c (g A), (stripGridCost hg N c).bound ?_, ?_⟩
  · let A : SquareTorusRows L 2 2 := fun _ _ _ ↦ 0
    have hk : k + 5 ≤ 2500 * N ^ 9 := (hcount A).symm.le.trans (evaluateLogNorm_cost A)
    have hn : N ≤ N ^ 9 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 9 by decide)
    omega
  intro η hη hη₁
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let e := (2 / Real.log (N : ℝ) + Real.log (2 / (η / 2)) / (N : ℝ)) * N
  have hlog : Real.log (8 / η) = Real.log (2 / (η / 2)) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hbound : (e + Real.log 2) / (N : ℝ) =
      2 / Real.log (N : ℝ) + Real.log (8 / η) / (N : ℝ) := by
    rw [hlog, add_div, show e / (N : ℝ) =
      2 / Real.log (N : ℝ) + Real.log (2 / (η / 2)) / (N : ℝ) from mul_div_cancel_right₀ _ hn.ne']
    ring
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (stripGood (L := L) hη hη₁)
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  intro h
  let A := gaussianGraphRows x
  have ha := h.1
  rw [heval] at ha
  have err := stripGrid_error N c (g A) _ e ha h.2.1 h.2.2
  exact hx.not_ge ((div_le_div_of_nonneg_right err hn.le).trans_eq hbound)

end PEPSProofs.Circuit
