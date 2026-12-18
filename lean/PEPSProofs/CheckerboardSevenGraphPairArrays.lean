import PEPSProofs.CheckerboardSevenGraphPairExchange
import PEPSProofs.CheckerboardSevenTracedRows
import PEPSProofs.CheckerboardSevenPointProbe

/-! The plain white draw and conjugate black draw give the joint empirical covariance. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate
open scoped Kronecker MatrixOrder

variable {B J : Type*} [Fintype B] [Fintype J] {a b : ℕ}

def whiteRows (z : Sample (Fin b × Fin 7)) (j : Fin b) (t : Fin 7 × Unit) :=
  coordinate (j,t.1) z

theorem white_emission (z : Sample (Fin b × Fin 7)) :
    incoming (emission (whiteRows z) vacuum) =
      (draws z).submatrix id (Equiv.prodUnique (Fin b) Unit) := by
  ext d j
  simp only [incoming, emission, vacuum, whiteRows, PiLp.toLp_apply, Fintype.sum_unique, one_mul]
  rfl

theorem white_gram (z : Sample (Fin b × Fin 7)) :
    incoming (emission (whiteRows z) vacuum) * (incoming (emission (whiteRows z) vacuum))ᴴ =
      draws z * (draws z)ᴴ := by
  rw [white_emission]
  ext d e
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (Equiv.prodUnique (Fin b) Unit).sum_comp]
  rfl

omit [Fintype B] in
theorem attach_density {K R : Type*} [Fintype R]
    (ψ : Input B J) (φ : Input K R) :
    incoming (attach ψ φ) * (incoming (attach ψ φ))ᴴ =
      (incoming φ * (incoming φ)ᴴ) ⊗ₖ (incoming ψ * (incoming ψ)ᴴ) := by
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  rfl

def arrayEnergy (ψ : Input B J) (z : Sample (Fin b × Fin 7)) (x : Sample (Fin a × (Fin 7 × B))) :=
  pairEnergy (whiteRows z) (rawRows x) ψ / ((a : ℝ) * b * 7)

theorem array_trace (ψ : Input B J) (z : Sample (Fin b × Fin 7)) (x : Sample (Fin a × (Fin 7 × B))) :
    arrayEnergy ψ z x =
      gaussianProbeTrace (gaussianProbeMatrix z ⊗ₖ (incoming ψ * (incoming ψ)ᴴ)) x / 7 := by
  rw [arrayEnergy, pairEnergy, div_mul_eq_div_div, div_mul_eq_div_div,
    probe_gram, attach_density, white_gram, draws_gram z, Matrix.smul_kronecker,
    gaussianProbeTrace, gaussianProbeTrace, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul, div_eq_inv_mul _ (b : ℝ)]

def arrayMoment (a b : ℕ) (r : ℝ) (ψ : Input B J) :=
  ∫⁻ z, ∫⁻ x, readoutInverseEnergy r (arrayEnergy ψ z x)
    ∂law (Fin a × (Fin 7 × B)) ∂law (Fin b × Fin 7)

theorem array_measurable (a b : ℕ) (r : ℝ) :
    Measurable (fun t : (Input B J × Sample (Fin b × Fin 7)) × Sample (Fin a × (Fin 7 × B)) ↦
      readoutInverseEnergy r (arrayEnergy t.1.1 t.1.2 t.2)) := by
  apply (measurable_readoutInverseEnergy r).comp
  simp only [arrayEnergy, pairEnergy, energy_eq, rawRows, attach, emission, whiteRows,
    PiLp.toLp_apply, coordinate_apply]
  fun_prop

theorem measurable_arrayMoment (a b : ℕ) (r : ℝ) :
    Measurable (arrayMoment (B := B) (J := J) a b r) :=
  (array_measurable a b r).lintegral_prod_right'.lintegral_prod_right'

theorem array_average {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {ψ : Y → Input B J} {A : Y → Matrix B B ℂ} (a b : ℕ) (r : ℝ)
    (he : ∀ y, incoming (ψ y) * (incoming (ψ y))ᴴ = A y)
    (hm : ∀ i j, Measurable (fun y ↦ A y i j)) :
    (∫⁻ y, arrayMoment a b r (ψ y) ∂ν) = TracedDimer.moment ν A r a b := by
  have hj : Measurable (fun z : TracedDimer.Draw B Y a b ↦
      readoutInverseEnergy r (TracedDimer.energy A z)) :=
    (measurable_readoutInverseEnergy r).comp (TracedDimer.measurable_energy hm)
  unfold TracedDimer.moment
  rw [lintegral_prod _ hj.aemeasurable, lintegral_prod_symm _ hj.lintegral_prod_right'.aemeasurable]
  simp only [arrayMoment, array_trace, he, TracedDimer.energy]

end PEPSProofs.ReadoutBorn.SevenBoundary
