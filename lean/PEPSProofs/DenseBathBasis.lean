import PEPSProofs.DenseBathNormApproximation
import PEPSProofs.ReadoutBasis

/-! Transfer original-law fixed-profile decay to arbitrary prescribed
unit-vector projections by rotating the physical coordinate at each site. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

section FixedBasis

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} [NeZero p]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The selected row of the rotation contracts with the prescribed unit
vector. Sites outside the measurement set keep their original coordinates. -/
theorem exists_denseBathBasisRotation (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) :
    ∃ W : V → Matrix.unitaryGroup (Fin p) ℂ,
      (∀ v : c.removed, ∀ s, (W v.1 : Matrix (Fin p) (Fin p) ℂ) 0 s = star (φ v s)) ∧
      (∀ v, v ∉ c.removed → W v = 1) := by
  classical
  have hSite (v : c.removed) :
      ∃ U : Matrix.unitaryGroup (Fin p) ℂ,
        ∀ s, (U : Matrix (Fin p) (Fin p) ℂ) 0 s = star (φ v s) := by
    let ψ : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (φ v)
    have hψ : ‖ψ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simpa only [ψ, PiLp.toLp_apply, Complex.sq_norm, one_pow] using hφ v
    let e : EuclideanSpace ℂ (Fin p) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    obtain ⟨U, hu⟩ := QICLean.HaarProjection.exists_unitary_mulVec_eq he hψ
    have hcol (s : Fin p) : (U : Matrix (Fin p) (Fin p) ℂ) s 0 = φ v s := by
      simpa [e, ψ, Matrix.col_apply] using congrFun hu s
    refine ⟨star U, fun s => ?_⟩
    change star ((U : Matrix (Fin p) (Fin p) ℂ) s 0) = star (φ v s)
    rw [hcol]
  choose W hW using hSite
  refine ⟨fun v => if hv : v ∈ c.removed then W ⟨v, hv⟩ else 1, ?_, ?_⟩
  · intro v s
    simpa only [dite_eq_left v.2] using hW v s
  · intro v hv
    simp only [dite_eq_right hv]

private theorem denseBath_doubleContraction_scaled (T : SiteOperators G D) (a : V → ℂ) :
    doubleContraction (fun v ↦ a v • T v) = (∏ v, a v) * doubleContraction T := by
  simp only [doubleContraction, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.mul_sum]

private theorem denseBath_projectedPartial_scaled (c : Cut G) (A : SiteRows G D p)
    (φ : c.removed → Fin p → ℂ) (U : Finset V)
    (W : V → Matrix.unitaryGroup (Fin p) ℂ)
    (hrow : ∀ v : c.removed, ∀ s, (W v.1 : Matrix (Fin p) (Fin p) ℂ) 0 s = star (φ v s))
    (hkeep : ∀ v, v ∉ c.removed → W v = 1) :
    partialContraction (c.projectedSiteRows A φ) U =
      (∏ v ∈ U, c.projectedGaussianSiteScale p v) *
        partialContraction (bornDefectRows (basisRows W A) c.removed (fun _ ↦ 0)) U := by
  classical
  let B := bornDefectRows (basisRows W A) c.removed (fun _ ↦ 0)
  let a (v : V) := if v ∈ U then c.projectedGaussianSiteScale p v else 1
  have hOperator : activityOperators (c.projectedSiteRows A φ) U =
      fun v => (a v : ℂ) • activityOperators B U v := by
    funext v
    by_cases hv : v ∈ U
    · rw [activityOperators, ite_eq_left hv, activityOperators, ite_eq_left hv]
      by_cases hw : v ∈ c.removed
      · ext i j
        rw [c.projectedSiteGram_removed A φ ⟨v, hw⟩ i j]
        rw [Matrix.smul_apply, bornDefectRows_gram (NeZero.ne p) (basisRows W A)
          c.removed (fun _ ↦ 0) ⟨v, hw⟩ i j]
        simp [a, hv, Cut.projectedGaussianSiteScale, hw, basisRows, hrow ⟨v, hw⟩, mul_assoc]
      · have hB : B v = A v := by
          funext s i
          simp [B, bornDefectRows, hw, basisRows, hkeep v hw, Matrix.one_apply]
        have hProj : c.projectedSiteRows A φ v = A v :=
          c.projectedSiteRows_remaining A φ ⟨v, hw⟩
        simp [activeGram, hB, hProj, a, hv, Cut.projectedGaussianSiteScale, hw]
    · simp [activityOperators, hv, a]
  have hProd : (∏ v, (a v : ℂ)) = ((∏ v ∈ U, c.projectedGaussianSiteScale p v : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod]
    congr 1
    simp only [a, ← Finset.prod_filter]
    congr 1
    ext v
    simp
  unfold partialContraction
  rw [hOperator, denseBath_doubleContraction_scaled, hProd, Complex.re_ofReal_mul, mul_div_assoc]

end FixedBasis

section Torus

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [NeZero p]

/-- The mean-normalized contraction after arbitrary physical projection is
the sharp outcome-zero contraction in the selected rotated coordinates. -/
theorem denseBathMeanNormalizedWeight_eq_basis (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ) (U : Finset (TorusVertex L L))
    (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ)
    (hrow : ∀ v : c.removed, ∀ s, (W v.1 : Matrix (Fin p) (Fin p) ℂ) 0 s = star (φ v s))
    (hkeep : ∀ v, v ∉ c.removed → W v = 1) :
    denseBathMeanNormalizedWeight c A φ U =
      partialContraction (bornDefectRows (basisRows W A) c.removed (fun _ ↦ 0)) U := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hn : (∏ v ∈ U, c.projectedGaussianSiteScale p v) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    unfold Cut.projectedGaussianSiteScale
    split
    · exact inv_ne_zero hp
    · exact one_ne_zero
  rw [denseBathMeanNormalizedWeight, denseBath_projectedPartial_scaled c A φ U W hrow hkeep]
  exact mul_div_cancel_left₀ _ hn

/-- Original-law decay for one fixed computational outcome gives the same
decay for arbitrary prescribed local unit vectors at the same sites. -/
theorem denseBathFixedProfileDecay_of_sharpZero (c : Cut (torusGraph L L))
    (φ : c.removed → Fin p → ℂ) (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) {C β : ℝ}
    (hSharp : DenseBathFixedProfileDecay
      (fun z : gaussianGraphSamples (torusGraph L L) D p ↦
        bornDefectRows (gaussianGraphRows z) c.removed (fun _ ↦ 0)) C β) :
    DenseBathFixedProfileDecay (c.projectedGaussianRows (D := D) φ) C β := by
  obtain ⟨W, hrow, hkeep⟩ := exists_denseBathBasisRotation c φ hφ
  apply denseBathFixedProfileDecay_of_meanNormalized c φ
  intro U v w hvw hv hw μ F M
  let M₀ (z : gaussianGraphSamples (torusGraph L L) D p) :=
    |Real.log (denseBathCrossRatio (bornDefectRows (gaussianGraphRows z) c.removed (fun _ ↦ 0)) U v w)|
  have hF (z : gaussianGraphSamples (torusGraph L L) D p) (T : Finset (TorusVertex L L)) :
      F z T = partialContraction
        (bornDefectRows (gaussianGraphRows (basisSample W z)) c.removed (fun _ ↦ 0)) T := by
    rw [gaussianGraphRows_basisSample W]
    exact denseBathMeanNormalizedWeight_eq_basis c _ φ T W hrow hkeep
  have hM : M = M₀ ∘ basisSample W := by
    funext z
    simp only [Function.comp_apply, M, M₀, denseBathCrossRatio, hF]
  have hMP := basisSample_measurePreserving (G := torusGraph L L) (D := D) W
  obtain ⟨hInt, hBound⟩ := hSharp U v w hvw hv hw
  rw [hM]
  exact ⟨hMP.integrable_comp_of_integrable hInt, (hMP.integral_comp' M₀).trans_le hBound⟩

/-- Choose any label in each stipulated orthonormal measurement basis.
The decay constants are the same as for the computational outcome. -/
theorem denseBathFixedProfileDecay_of_sharpZero_basis (c : Cut (torusGraph L L))
    (b : c.removed → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    (y : c.removed → Fin p) {C β : ℝ}
    (hSharp : DenseBathFixedProfileDecay
      (fun z : gaussianGraphSamples (torusGraph L L) D p ↦
        bornDefectRows (gaussianGraphRows z) c.removed (fun _ ↦ 0)) C β) :
    DenseBathFixedProfileDecay
      (c.projectedGaussianRows (D := D) (fun v s ↦ (b v (y v)).ofLp s)) C β := by
  apply denseBathFixedProfileDecay_of_sharpZero c _ _ hSharp
  intro v
  simp only [Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq,
    OrthonormalBasis.norm_eq_one, one_pow]

end Torus

end PEPSProofs.ReadoutBorn
