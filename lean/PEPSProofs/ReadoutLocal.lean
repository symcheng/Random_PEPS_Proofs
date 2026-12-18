import PEPSProofs.ReadoutHistory
import PEPSProofs.GraphGaussian
import PEPSProofs.TorusPrefixGeometry

/-! Same-input local conditionals and the weighted determinant in the
true-history readout proof. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Set the outcome at the next site. -/
def extendReport (h : V → Option (Fin 2)) (v : V) (a : Fin 2) : V → Option (Fin 2) :=
  Function.update h v (some a)

/-- Readout from a region with independently traced exposed virtual bonds.
A zero-weight region is assigned the uniform binary distribution. -/
def conditionalReport (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2)) (U : Finset V)
    (v : V) (a : Fin 2) : ℝ :=
  if contraction A q h U = 0 then 1 / 2
  else contraction A q (extendReport h v a) U / (2 * contraction A q h U)

/-- The finite binary total variation formula. -/
def totalVariation (P Q : Fin 2 → ℝ) : ℝ :=
  (∑ a : Fin 2, |P a - Q a|) / 2

/-- The input-wise error averages over the true noisy Born history. -/
def stepError (A : SiteRows G D 2) (q : ℝ) (H : Finset V) (B : Finset V) (v : V) : ℝ :=
  ∑ h : H → Fin 2, historyProbability A q H h *
    totalVariation (conditionalReport A q (history H h) Finset.univ v)
      (conditionalReport A q (history H h) B v)

/-- The paper's one-step quantity on the original independent Gaussian law. -/
def torusStepError {L : ℕ} [NeZero L] [Fact (1 < L)] (D : ℕ) (q : ℝ)
    (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ) : ℝ :=
  ∫ z, stepError (gaussianGraphRows z) q H (torusPrefixBall v R) v ∂
    gaussianGraphLaw (torusGraph L L) D 2

theorem contraction_half (A : SiteRows G D 2) (h : V → Option (Fin 2)) (U : Finset V) :
    contraction A (1 / 2) h U = partialContraction A U := by
  rw [← contraction_empty_history A (1 / 2) U]
  apply congrArg (fun w ↦ contractWeights A w U)
  funext v s
  cases hv : h v with
  | none => simp [effectWeight, hv]
  | some a =>
      by_cases has : a = s <;> norm_num [effectWeight, hv, flipWeight, has]

/-- This is the exact fair-coin conclusion of thm:readout-born-locality. -/
theorem conditionalReport_half (A : SiteRows G D 2) (h : V → Option (Fin 2)) (U : Finset V)
    (v : V) (a : Fin 2) : conditionalReport A (1 / 2) h U v a = 1 / 2 := by
  unfold conditionalReport
  rw [contraction_half, contraction_half]
  split
  · rfl
  · rename_i hA
    field_simp

theorem torusStepError_half {L : ℕ} [NeZero L] [Fact (1 < L)] (D : ℕ)
    (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ) :
    torusStepError D (1 / 2) H v R = 0 := by
  simp only [torusStepError, stepError, totalVariation, conditionalReport_half, sub_self, abs_zero,
    Finset.sum_const_zero, zero_div, mul_zero, integral_zero]

/-- Exact pointwise determinant after cancelling the full-prefix normalization. -/
theorem weighted_conditionalReport_difference (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (hD : D ≠ 0) (H : Finset V) (h : H → Fin 2) (v : V) (a : Fin 2) (B : Finset V)
    (hFull : 0 < contraction A q (history H h) Finset.univ)
    (hLocal : 0 < contraction A q (history H h) B)
    (hEmpty : 0 < contraction A q (fun _ ↦ none) Finset.univ) :
    let f := contraction A q (history H h)
    let g := contraction A q (extendReport (history H h) v a)
    historyProbability A q H h *
      |conditionalReport A q (history H h) Finset.univ v a - conditionalReport A q (history H h) B v a| =
      |g Finset.univ * f B - f Finset.univ * g B| /
        ((2 : ℝ) ^ (H.card + 1) * contraction A q (fun _ ↦ none) Finset.univ * f B) := by
  intro f g
  have hFull' : f Finset.univ ≠ 0 := hFull.ne'
  have hLocal' : f B ≠ 0 := hLocal.ne'
  have hden : 0 < 2 * f Finset.univ * f B := mul_pos (mul_pos (by norm_num) hFull) hLocal
  have hEq :
      g Finset.univ / (2 * f Finset.univ) - g B / (2 * f B) =
        (g Finset.univ * f B - f Finset.univ * g B) / (2 * f Finset.univ * f B) := by
    field_simp [hFull', hLocal']
  rw [historyProbability_eq_contraction A hq hq₁ hD]
  simp only [conditionalReport, ite_eq_right hFull.ne', ite_eq_right hLocal.ne']
  change f Finset.univ / _ * |g Finset.univ / (2 * f Finset.univ) - g B / (2 * f B)| = _
  rw [hEq, abs_div, abs_of_pos hden, pow_succ]
  field_simp [hFull', hLocal', hEmpty.ne']

end PEPSProofs.ReadoutBorn
