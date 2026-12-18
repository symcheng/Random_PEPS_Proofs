import PEPSProofs.GaugeGroupingExteriorTrace
import PEPSProofs.CheckerboardSevenFanRotation

/-! The terminal energy is a positive real linear test of one virtual bond. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder
open PEPSProofs.GaugeGrouping

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]

def readBond (A : Matrix O (Fin D) ℂ) : Bond D →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((exteriorGramTrace Aᴴ).toLinearMap.restrictScalars ℝ)

theorem readBond_apply (A : Matrix O (Fin D) ℂ) (M : Bond D) :
    readBond A M = (A * (M * Aᴴ)).trace.re := by
  change (Aᴴᴴ * (M * Aᴴ)).trace.re = _
  rw [Matrix.conjTranspose_conjTranspose]

theorem readBond_pos (A : Matrix O (Fin D) ℂ) (M : Bond D) (h : M.PosSemidef) :
    0 ≤ readBond A M := by
  classical
  exact (Complex.nonneg_iff.mp ((exteriorGramTrace Aᴴ).map_nonneg h.nonneg)).1

theorem readBond_gram {R : Type*} [Fintype R] (A : Matrix O (Fin D) ℂ)
    (V : Matrix (Fin D) R ℂ) :
    readBond A (V * Vᴴ) = ∑ o, ∑ r, ‖(A * V) o r‖ ^ 2 := by
  rw [readBond_apply, Matrix.mul_assoc V, ← Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq, Finset.sum_comm]

def unpackLeg (X : Matrix (Leg D) J ℂ) : Matrix (Fin D) (Fin 2 × J) ℂ :=
  fun d t ↦ X (t.1, d) t.2

theorem unpack_gram (X : Matrix (Leg D) J ℂ) :
    partialTraceLeft (X * Xᴴ) = unpackLeg X * (unpackLeg X)ᴴ := by
  ext d e
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, unpackLeg]

def bundleAt (ψ : Bundle B J D) (b : B) : Matrix (Leg D) J ℂ :=
  fun i j ↦ ψ (b, j, i)

omit [Fintype B] [Fintype J] in
theorem spin_entry (U : Rotation D) (ψ : Bundle B J D) (b : B) (d : Fin D)
    (r : Fin 2 × J) :
    spin U ψ ((b, d), r) = unpackLeg (U.valᴴ * bundleAt ψ b) d r := by
  rfl

theorem bundle_trace (ψ : Bundle B J D) (b : B) (hψ : ‖ψ‖ = 1)
    (hb : ∀ t, live ψ t → t = b) :
    (bundleAt ψ b * (bundleAt ψ b)ᴴ).trace = 1 := by
  have ht : ∀ t, t ≠ b → ∀ r, ψ (t, r) = 0 :=
    fun t ht r ↦ by_contra fun h ↦ ht (hb t ⟨r, h⟩)
  have hn := EuclideanSpace.norm_sq_eq ψ
  rw [hψ, one_pow, Fintype.sum_prod_type, Finset.sum_eq_single b] at hn
  · apply Complex.ext
    · rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
        Complex.one_re, hn, Fintype.sum_prod_type]
      rfl
    · exact (Complex.nonneg_iff.mp
        (posSemidef_self_mul_conjTranspose (bundleAt ψ b)).trace_nonneg).2.symm
  · intro t _ htb
    simp [ht t htb]
  · simp

def atLabel (A : O → B × Fin D → ℂ) (b : B) : Matrix O (Fin D) ℂ :=
  fun o d ↦ A o (b, d)

omit [Fintype O] [Fintype J] in
theorem spin_contract (U : Rotation D) (ψ : Bundle B J D) (b : B)
    (hb : ∀ t, live ψ t → t = b) (A : O → B × Fin D → ℂ) (o : O) (r : Fin 2 × J) :
    (∑ t, spin U ψ (t, r) * A o t) =
      (atLabel A b * unpackLeg (U.valᴴ * bundleAt ψ b)) o r := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [spin_entry, mul_comm]; rfl
  · intro t _ ht
    have hz : bundleAt ψ t = 0 := by
      ext i j
      exact by_contra fun h ↦ ht (hb t ⟨(j, i), h⟩)
    simp [spin_entry, hz, unpackLeg]
  · simp

theorem spin_energy (U : Rotation D) (ψ : Bundle B J D) (b : B)
    (hb : ∀ t, live ψ t → t = b) (A : O → B × Fin D → ℂ) :
    energy A (spin U ψ) =
      readBond (atLabel A b) (output U (bundleAt ψ b * (bundleAt ψ b)ᴴ)) := by
  have he : U.valᴴ * (bundleAt ψ b * (bundleAt ψ b)ᴴ) * U.val =
      (U.valᴴ * bundleAt ψ b) * (U.valᴴ * bundleAt ψ b)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [output, he, unpack_gram, readBond_gram, energy_eq]
  simp_rw [spin_contract U ψ b hb]

theorem spin_haar (ψ : Bundle B J D) (hψ : ‖ψ‖ = 1) (b : B) (hb : ∀ t, live ψ t → t = b)
    (A : O → B × Fin D → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ U, readoutInverseEnergy r (energy A (spin U ψ)) ∂unitaryHaar (Leg D)) ≤
      ∫⁻ y, readoutInverseEnergy r (readBond (atLabel A b) (donorDensity y)) ∂law (Leg D) := by
  simp_rw [spin_energy _ ψ b hb]
  exact haar_mixture (posSemidef_self_mul_conjTranspose _) (bundle_trace ψ b hψ hb)
    ((measurable_readoutInverseEnergy r).comp (measurable_energy _))
    (inverse_convex hr _ (readBond_pos _))

end PEPSProofs.ReadoutBorn.SevenBoundary
