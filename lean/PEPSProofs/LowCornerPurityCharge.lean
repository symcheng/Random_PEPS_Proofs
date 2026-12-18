import PEPSProofs.LowCornerPurityCost
import PEPSProofs.LowCornerCost

/-! The full exterior average for one endpoint of the normalized
difference. The same purity correction multiplies both branches. -/

open Matrix MeasureTheory PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open FrontierHaar (boundaryHaar)

private theorem scale_charge_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w X Y : Ω → ℝ} {k f r V U : ℝ} (hk : 1 ≤ k) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (hw : ∀ z, 0 ≤ w z) (hx : ∀ z, 0 ≤ X z) (hy : ∀ z, 0 ≤ Y z)
    (hi : Integrable (fun z ↦ w z * X z) μ ∧ (∫ z, w z * X z ∂μ) ≤ V)
    (hj : Integrable (fun z ↦ w z * Y z) μ ∧ (∫ z, w z * Y z ∂μ) ≤ U) :
    let g := fun z ↦ w z * charge k f r (X z) (Y z)
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤ charge k f r V U := by
  intro g
  have he : g = fun z ↦ charge k f r (w z * X z) (w z * Y z) :=
    funext fun z ↦ (charge_scale (hw z)).symm
  rw [he]
  exact charge_integral hk hf hr (fun z ↦ mul_nonneg (hw z) (hx z))
    (fun z ↦ mul_nonneg (hw z) (hy z)) hi.1 hj.1 hi.2 hj.2

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} [NeZero D]

/-- Exterior cost expressed with the numbered joint marginal on the
fresh and spectator registers. Any of the eligible profiles can be
used for the purity weight. -/
theorem charge_weighted (h : Pair D p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' T : Finset V) (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hU : c.freshNeighbors x ⊆ U) (hU' : c.freshNeighbors x ⊆ U') (hT : c.freshNeighbors x ⊆ T)
    (hspec : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U)
    (hspec' : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U')
    (hspecT : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ T)
    {f r : ℝ} (hf : 0 ≤ f) (hr : 0 ≤ r) :
    let μ := gaussianGraphLaw G D p
    let k := p * D ^ ((c.profile x).1 + (c.profile x).2)
    let B := numberedState c x hx h.bounds.1 h.bounds.2.2.1
    let es := checkerboardMixedHaarList c x ∅ h.bounds.1 h.bounds.2.2.1
    let A := fun z ↦ B z U - B z U'
    let g := fun z : gaussianGraphSamples G D p ↦
      (1 + (excess k : ℝ) * ‖partialTraceRight (B z T)‖ ^ 2) *
        charge k f r (∫ W, spectatorEnergy es (A z) W ∂boundaryHaar es)
          (frobeniusNormSq (partialTraceRight (A z)))
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U U'
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤ charge k f r (branch D p c x true E) (branch D p c x false E) := by
  intro μ k B es A g E
  have hk : 6 ≤ k := by
    refine h.bounds.2.2.2.trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.le_self_pow (by omega) D
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  let w := fun z ↦ 1 + (excess k : ℝ) * ‖partialTraceRight (B z T)‖ ^ 2
  let X := fun z ↦ ∫ W, spectatorEnergy es (A z) W ∂boundaryHaar es
  let Y := fun z ↦ frobeniusNormSq (partialTraceRight (A z))
  have hw (z) : 0 ≤ w z := add_nonneg zero_le_one (mul_nonneg (excess_nonneg hk) (sq_nonneg _))
  have hX (z) : 0 ≤ X z := integral_nonneg (spectatorEnergy_nonneg es (A z))
  have hY (z) : 0 ≤ Y z := sq_nonneg _
  exact scale_charge_integral hk' hf hr hw hX hY
    (spectator_weighted h c x hx U U' T hdeg ho hU hU' hT hspec hspec' hspecT)
    (scalar_weighted h c x hx U U' T hdeg ho hU hU' hT hspec hspec' hspecT)

end PEPSProofs.LowCorner
