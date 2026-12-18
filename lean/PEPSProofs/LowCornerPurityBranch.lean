import PEPSProofs.LowCornerPurityGaussian
import PEPSProofs.LowCornerChord
import PEPSProofs.LowCornerStepBounds

/-! Summing the purity-weighted child comparison over all subsets of
fresh neighbours. The resulting rational coefficients are precisely
the masses used by the low-corner deletion step. -/

open MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)

variable {D p : ℕ}

theorem mass_real (D p n j : ℕ) :
    (mass D p n j : ℝ) = (1 / (D : ℝ)) ^ (4 - n - j) *
      (1 + (excess (p * D ^ n) : ℝ) * gain D (4 - n) j) := by
  simp only [mass, excess, gain, Nat.cast_mul, Nat.cast_pow, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, mul_assoc]

private theorem integrate_excess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f q : Ω → ℝ} {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hf : Integrable f μ) (hi : Integrable (fun z ↦ q z * f z) μ)
    (hb : (∫ z, q z * f z ∂μ) ≤ b * ∫ z, f z ∂μ) :
    let g := fun z ↦ (1 + a * q z) * (r * f z)
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤ r * (1 + a * b) * ∫ z, f z ∂μ := by
  intro g
  have hg : g = fun z ↦ r * (f z + a * (q z * f z)) := by
    funext z
    unfold g
    ring
  rw [hg]
  refine ⟨(hf.add (hi.const_mul a)).const_mul r, ?_⟩
  rw [integral_const_mul, integral_add hf (hi.const_mul a), integral_const_mul, mul_assoc,
    add_mul, one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb ha)) hr

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem single_weighted (h : Pair D p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' T : Finset V) (keep : Bool) (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hU : c.freshNeighbors x ⊆ U) (hU' : c.freshNeighbors x ⊆ U') (hT : c.freshNeighbors x ⊆ T)
    {J : Finset V} (hJ : J ⊆ c.freshNeighbors x) :
    let μ := gaussianGraphLaw G D p
    let n := (c.profile x).1 + (c.profile x).2
    let g := fun z : gaussianGraphSamples G D p ↦
      (1 + (excess (p * D ^ n) : ℝ) * ‖inputDensity c x hx (gaussianGraphRows z) T‖ ^ 2) *
        ((1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
          (c.child x J keep).observedErrorAt (gaussianGraphRows z) U U')
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤ (mass D p n J.card : ℝ) *
      (c.child x J keep).gaussianErrorMean (D := D) (p := p) U U' := by
  intro μ n g
  let _ : NeZero D := ⟨by have := h.bounds.1; omega⟩
  have hp : 1 < p := h.bounds.2.2.1
  have hk : 6 ≤ p * D ^ n := by
    refine h.bounds.2.2.2.trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.le_self_pow (by unfold n; omega) D
  have hf := (c.child x J keep).integrable_gaussianErrorAt (D := D) hp U U'
  obtain ⟨hi, hb⟩ := gaussian_weighted c x hx h U U' T keep hJ hU hU' hT
  have i : (c.freshNeighbors x).card = 4 - n := by
    have hsum := c.profile_fresh_sum x
    unfold n
    omega
  rw [mass_real, ← i, ← card_sdiff_of_subset hJ]
  exact integrate_excess (excess_nonneg hk) (by positivity) hf hi hb

/-- Outer estimate for one whole deletion branch. Both spectator
choices have the same weights. -/
theorem branch_weighted (h : Pair D p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' T : Finset V) (keep : Bool) (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hU : c.freshNeighbors x ⊆ U) (hU' : c.freshNeighbors x ⊆ U') (hT : c.freshNeighbors x ⊆ T) :
    let μ := gaussianGraphLaw G D p
    let k := p * D ^ ((c.profile x).1 + (c.profile x).2)
    let g := fun z : gaussianGraphSamples G D p ↦
      (1 + (excess k : ℝ) * ‖inputDensity c x hx (gaussianGraphRows z) T‖ ^ 2) *
        ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
          (c.child x J keep).observedErrorAt (gaussianGraphRows z) U U'
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤
      branch D p c x keep (fun d ↦ d.gaussianErrorMean (D := D) (p := p) U U') := by
  intro μ k g
  have hJ (J : Finset V) (hj : J ∈ (c.freshNeighbors x).powerset) :=
    single_weighted h c x hx U U' T keep hdeg ho hU hU' hT (mem_powerset.mp hj)
  simp only [g, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun J hj ↦ (hJ J hj).1), ?_⟩
  rw [integral_finsetSum _ (fun J hj ↦ (hJ J hj).1)]
  exact sum_le_sum fun J hj ↦ (hJ J hj).2

end PEPSProofs.LowCorner
