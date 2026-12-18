import PEPSProofs.AmplitudeFinitePowersProbe
import PEPSProofs.AmplitudeFinitePowersTrace
import PEPSProofs.GaussianDeletion

/-! Exact centered second moment of the physical-dimension-one insertion. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open QICLean.ComplexGaussian
open scoped Matrix ComplexOrder ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

def columnWeights (ρ : Matrix I I ℂ) (a : (Fin 1 × I) × (Fin 1 × I)) : ℂ :=
  ρ a.2.2 a.1.2

theorem centered_readout (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (x : Sample (Fin 1 × I)) :
    deletionCenteredQuadratic (columnWeights ρ) x = ↑(gaussianProbeTrace ρ x - 1) := by
  have hz : (gaussianProbeTrace ρ x : ℂ) = (ρ * gaussianProbeMatrix x).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg (gaussianProbeMatrix_posSemidef x))).2
  rw [Complex.ofReal_sub, Complex.ofReal_one, hz, ← ht]
  simp only [deletionCenteredQuadratic, Fintype.sum_prod_type, Fin.sum_univ_one, columnWeights,
    centered, delta, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gaussianProbeMatrix_apply,
    gaussianSiteEntry, Nat.cast_one, inv_one, one_mul]
  rw [Finset.sum_comm]

theorem probe_variance (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let f := fun x : Sample (Fin 1 × I) ↦ (gaussianProbeTrace ρ x - 1) ^ 2
    Integrable f (law (Fin 1 × I)) ∧ (∫ x, f x ∂law (Fin 1 × I)) = purity ρ := by
  have he : (fun x ↦ (gaussianProbeTrace ρ x - 1) ^ 2) =
      fun x ↦ Complex.normSq (deletionCenteredQuadratic (columnWeights ρ) x) := by
    funext x
    rw [centered_readout hρ ht, Complex.normSq_ofReal, pow_two]
  dsimp only
  rw [he]
  constructor
  · have hmem : MemLp (deletionCenteredQuadratic (columnWeights ρ)) 2 (law (Fin 1 × I)) :=
      memLp_finsetSum _ fun a _ ↦ (memLp_centered a.1 a.2).const_mul _
    simpa only [Complex.normSq_eq_norm_sq] using hmem.norm.integrable_sq
  · have h := deletion_centered_quadratic_moment (columnWeights ρ)
    simp only [Complex.mul_conj, ← Complex.ofReal_sum, integral_complex_ofReal] at h
    rw [Complex.ofReal_injective h]
    simpa only [columnWeights, Fintype.sum_prod_type, Fin.sum_univ_one, Complex.normSq_eq_norm_sq,
      hρ.isHermitian.eq, purity] using (Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq ρ).symm

theorem probe_log_bound (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let f := fun x : Sample (Fin 1 × I) ↦ Real.log (gaussianProbeTrace ρ x)
    Integrable f (law (Fin 1 × I)) ∧
      (∫ x, |f x| ∂law (Fin 1 × I)) ≤ logFactor * purity ρ ^ (1 / 8 : ℝ) := by
  obtain ⟨hi, hh⟩ := probe_half hρ ht
  obtain ⟨hv, he⟩ := probe_variance hρ ht
  rw [← he]
  exact mean_log_of_variance (measurable_gaussianProbeTrace ρ)
    (gaussianProbeTrace_ae_pos_of_pos one_pos ρ hρ ht) hi hh hv

end PEPSProofs.AmplitudeFinitePowers
