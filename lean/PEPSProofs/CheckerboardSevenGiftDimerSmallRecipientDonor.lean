import PEPSProofs.CheckerboardSevenGiftDimerRecipient
import PEPSProofs.BornClosedProbeMoments
import Mathlib.Analysis.Convex.Mul

/-! Holding the retained covariance fixed, a trace-one donated
covariance is a convex mixture of identical marginal probe laws. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private def donorColumnBlock {a D K : ℕ} (j : Fin K) (x : Sample (Fin a × (Fin D × Fin K))) :
    Sample (Fin a × Fin D) :=
  WithLp.toLp 2 fun k ↦ x ((k.1.1, (k.1.2, j)), k.2)

private theorem donorColumnBlock_measurePreserving {a D K : ℕ} (j : Fin K) :
    MeasurePreserving (donorColumnBlock (a := a) (D := D) j)
      (law (Fin a × (Fin D × Fin K))) (law (Fin a × Fin D)) := by
  let e : Fin D ↪ Fin D × Fin K := ⟨fun i ↦ (i, j), fun _ _ h ↦ congrArg Prod.fst h⟩
  exact restrictGaussian_measurePreserving a e

/-- A convex moment of the joint probe is bounded by the same moment
of the probe against the retained covariance alone. The bound is
conditional on both fixed input matrices. -/
theorem gaussianProbeTrace_kronecker_convex_lintegral_le {a D K : ℕ} (ha : 0 < a)
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) (hAt : A.trace = 1)
    (B : Matrix (Fin K) (Fin K) ℂ) (hB : B.PosSemidef) (hBt : B.trace = 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ConvexOn ℝ (Set.Ioi 0) f)
    (hn : ∀ x, 0 < x → 0 ≤ f x) :
    (∫⁻ z : Sample (Fin a × (Fin D × Fin K)),
      ENNReal.ofReal (f (gaussianProbeTrace (A ⊗ₖ B) z)) ∂law (Fin a × (Fin D × Fin K))) ≤
    ∫⁻ z : Sample (Fin a × Fin D), ENNReal.ofReal (f (gaussianProbeTrace A z)) ∂law (Fin a × Fin D) := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let UB := hB.isHermitian.eigenvectorUnitary
  let U : Matrix.unitaryGroup (Fin D × Fin K) ℂ :=
    ⟨UA.val ⊗ₖ UB.val, Matrix.kronecker_mem_unitary UA.property UB.property⟩
  let v := hA.isHermitian.eigenvalues
  let w := hB.isHermitian.eigenvalues
  let diagA := Matrix.diagonal (fun i ↦ (v i : ℂ))
  have hDiagA : UA.valᴴ * A * UA.val = diagA := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hDiag : U.valᴴ * (A ⊗ₖ B) * U.val =
      Matrix.diagonal (fun i : Fin D × Fin K ↦ ((v i.1 * w i.2 : ℝ) : ℂ)) :=
    dimer_kronecker_diagonalize A B hA.isHermitian hB.isHermitian
  have hSum : ∑ j, w j = 1 := by
    have h := congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
    simpa [hBt, Complex.re_sum, w] using h.symm
  let Y (j : Fin K) (z : Sample (Fin a × (Fin D × Fin K))) :=
    gaussianProbeTrace diagA (donorColumnBlock j (gaussianRotateRows a U z))
  have hPres (j : Fin K) : MeasurePreserving (fun z ↦ donorColumnBlock j (gaussianRotateRows a U z))
      (law (Fin a × (Fin D × Fin K))) (law (Fin a × Fin D)) :=
    (donorColumnBlock_measurePreserving j).comp (gaussianRotateRows_measurePreserving a U)
  have hPos : ∀ᵐ z ∂law (Fin a × (Fin D × Fin K)), ∀ j, 0 < Y j z := by
    have hDiagPos : diagA.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Complex.nonneg_iff.mpr ⟨hA.eigenvalues_nonneg i, Complex.ofReal_im (v i)⟩
    have hDiagTr : diagA.trace = 1 := by
      rw [← hDiagA, Matrix.trace_mul_cycle,
        show UA.val * UA.valᴴ = 1 from Unitary.coe_mul_star_self UA, Matrix.one_mul, hAt]
    rw [ae_all_iff]
    intro j
    exact (hPres j).quasiMeasurePreserving.ae (p := fun x ↦ 0 < gaussianProbeTrace diagA x)
      (gaussianProbeTrace_ae_pos_of_pos ha diagA hDiagPos hDiagTr)
  have hEq (z : Sample (Fin a × (Fin D × Fin K))) :
      gaussianProbeTrace (A ⊗ₖ B) z = ∑ j, w j * Y j z := by
    rw [← gaussianProbeTrace_conjugate U (A ⊗ₖ B) z, hDiag, gaussianProbeTrace_diagonal]
    simp only [gaussianDiagonalProbe, Y, diagA, gaussianProbeTrace_diagonal, Fintype.sum_prod_type,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have hColumn (x : Sample (Fin a × (Fin D × Fin K))) :
        gaussianArrayColumns (donorColumnBlock j x) i = gaussianArrayColumns x (i, j) := rfl
    rw [hColumn]
    ring
  simp_rw [hEq]
  refine convex_lintegral_mixture_le _ w hB.eigenvalues_nonneg hSum Y
    (fun j ↦ (measurable_gaussianProbeTrace diagA).comp (hPres j).measurable)
    hPos hf hc hn fun j ↦ ?_
  let F (z : Sample (Fin a × Fin D)) := ENNReal.ofReal (f (gaussianProbeTrace diagA z))
  have hF : Measurable F := (hf.comp (measurable_gaussianProbeTrace diagA)).ennreal_ofReal
  change (∫⁻ z, F (donorColumnBlock j (gaussianRotateRows a U z)) ∂law (Fin a × (Fin D × Fin K))) ≤ _
  rw [(hPres j).lintegral_comp hF]
  have hMeasure := (gaussianRotateRows_measurePreserving a UA).lintegral_comp hF
  simp_rw [F, ← hDiagA, gaussianProbeTrace_conjugate] at hMeasure
  simpa only [F, hDiagA] using hMeasure.ge

theorem gaussianProbeTrace_kronecker_inverse_lintegral_le {a D K : ℕ} (ha : 0 < a)
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) (hAt : A.trace = 1)
    (B : Matrix (Fin K) (Fin K) ℂ) (hB : B.PosSemidef) (hBt : B.trace = 1) (n : ℕ) :
    (∫⁻ z : Sample (Fin a × (Fin D × Fin K)),
      ENNReal.ofReal (gaussianProbeTrace (A ⊗ₖ B) z ^ (-(n : ℝ))) ∂law (Fin a × (Fin D × Fin K))) ≤
    ∫⁻ z : Sample (Fin a × Fin D), ENNReal.ofReal (gaussianProbeTrace A z ^ (-(n : ℝ))) ∂law (Fin a × Fin D) := by
  have hConv : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ (-(n : ℝ))) := by
    have h := convexOn_zpow (𝕜 := ℝ) (-(n : ℤ))
    simpa only [Real.rpow_neg_natCast] using h
  exact gaussianProbeTrace_kronecker_convex_lintegral_le ha A hA hAt B hB hBt
    (measurable_id'.pow_const _) hConv (fun _ hx ↦ Real.rpow_nonneg hx.le _)

#print axioms convex_lintegral_mixture_le
#print axioms dimer_kronecker_diagonalize
#print axioms gaussianProbeTrace_kronecker_convex_lintegral_le
#print axioms gaussianProbeTrace_kronecker_inverse_lintegral_le

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
