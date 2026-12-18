import PEPSProofs.CheckerboardSevenPointBlock
import PEPSProofs.CheckerboardSevenFanGift
import PEPSProofs.CheckerboardSevenFanDonor

/-! The empirical Gram is formed on the fresh Gaussian side of the contraction. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained
open scoped Kronecker MatrixOrder

variable {a : ℕ} {B J : Type*} [Fintype B] [Fintype J]

def incoming (ψ : Input B J) : Matrix B J ℂ :=
  fun b j ↦ ψ (b,j)

theorem probe_matrix (ψ : Input B J) (x : Sample (Fin a × B)) :
    energy (rawRows x) ψ =
      (((draws x)ᴴ * incoming ψ)ᴴ * ((draws x)ᴴ * incoming ψ)).trace.re := by
  rw [energy_eq, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, draws, incoming, rawRows, mul_comm]

theorem probe_gram (ψ : Input B J) (x : Sample (Fin a × B)) :
    energy (rawRows x) ψ / (a : ℝ) =
      gaussianProbeTrace (incoming ψ * (incoming ψ)ᴴ) x := by
  rw [probe_matrix, gaussianProbeTrace, draws_gram,
    Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, div_eq_inv_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (incoming ψ)]
  simp only [Matrix.mul_assoc]

theorem point_probe (a : ℕ) (r : ℝ) (ψ : Input B J) :
    pointMoment a r ψ =
      ∫⁻ x, readoutInverseEnergy r (gaussianProbeTrace (incoming ψ * (incoming ψ)ᴴ) x)
        ∂law (Fin a × B) := by
  simp_rw [pointMoment, probe_gram]

theorem probe_average [DecidableEq B] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {ψ : X → Input B J} {A : X → Matrix B B ℂ}
    (he : ∀ y, incoming (ψ y) * (incoming (ψ y))ᴴ = A y)
    (hm : ∀ i j, Measurable (fun y ↦ A y i j))
    (ht : ∀ᵐ y ∂μ, (A y).trace = 1) (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ y, pointMoment a r (ψ y) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (gaussianProbeTrace (A z.1) z.2 ^ (-r)) ∂μ.prod (law (Fin a × B)) := by
  have hp (y : X) : (A y).PosSemidef := by
    rw [← he y]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hj : Measurable (fun z : X × Sample (Fin a × B) ↦
      readoutInverseEnergy r (gaussianProbeTrace (A z.1) z.2)) :=
    (measurable_readoutInverseEnergy r).comp (measurable_probeTrace_joint hm)
  simp_rw [point_probe, he]
  exact (lintegral_lintegral_swap hj.aemeasurable).trans (inverse_probe_eq hm hp ht hr ha)

end PEPSProofs.ReadoutBorn.SevenBoundary
