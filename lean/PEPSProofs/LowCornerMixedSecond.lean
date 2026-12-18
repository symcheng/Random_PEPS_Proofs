import PEPSProofs.LowCornerMixedHaar
import PEPSProofs.LowCornerEndpoint

/-! Haar estimate for the reference square at a fixed draw of the Gaussian rows. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection
  boundaryRotatedObservable boundaryHaar boundaryFactor)

variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R] {D k : ℕ}

/-- A spectator measurement can be made on either side of the same Gaussian
row contraction, including on the identity spectator probe. -/
theorem mixed_joint_readout (S : Matrix (I × R) (I × R) ℂ) (g : Sample (Fin k × I))
    (F : Matrix R R ℂ) :
    readRight (deletionJointOutput S g) F = deletionRowOutput (readRight S F) g := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    { toFun := fun A ↦ deletionRowOutput A g
      map_add' := by
        intro A B
        simp only [deletionRowOutput, Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := by
        intro a A
        simp only [deletionRowOutput, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        exact smul_comm _ _ _ }
  have he : deletionJointOutput S g = Matrix.tensorMapId L S := by
    ext ⟨i,r⟩ ⟨j,u⟩
    rw [Matrix.tensorMapId_apply]
    exact congrFun (congrFun (deletionJointOutput_block S g r u) i) j
  rw [he, FrontierFive.Cut.readRight_tensorMapId]
  rfl

variable (es : List (Endpoint D)) [NeZero k]

/-- Pointwise in the Gaussian rows, average only the spectator Haar draws.
The trace on the right is the original nonnegative normalizer, with no
division by the trace and no full-rank assumption. -/
theorem mixed_second_bound (S : Joint es I) (hS : S.PosSemidef) (g : Sample (Fin k × I)) :
    let f (U : BoundarySample es) :=
      ∑ a, ‖Matrix.tracelessPart (deletionRowOutput (checkerboardSpectatorCoefficient es S U a) g)‖ ^ 2
    Integrable f (boundaryHaar es) ∧
      (∫ U, f U ∂boundaryHaar es) ≤
        boundaryFactor es * (deletionRowOutput (partialTraceRight S) g).trace.re ^ 2 := by
  intro f
  let B := deletionJointOutput S g
  have hB : B.PosSemidef := (hS.mul_mul_conjTranspose_same
    (deletionGaussianRows g ⊗ₖ (1 : Matrix (BoundaryIndex es) (BoundaryIndex es) ℂ))).smul
      (inv_nonneg.mpr (Nat.cast_nonneg k))
  have htr : B.trace = (deletionRowOutput (partialTraceRight S) g).trace := by
    have he := mixed_joint_readout S g (1 : Matrix (BoundaryIndex es) (BoundaryIndex es) ℂ)
    rw [readRight_one, readRight_one] at he
    rw [← Matrix.trace_partialTraceRight, ← he]
  have he (U : BoundarySample es) (a : BoundaryDirection es) :
      deletionRowOutput (checkerboardSpectatorCoefficient es S U a) g =
        checkerboardSpectatorCoefficient es B U a :=
    (mixed_joint_readout S g (boundaryRotatedObservable es U a)).symm
  have hf : Integrable f (boundaryHaar es) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    dsimp only [f]
    simp_rw [he]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    have h := coefficient_continuous es B a
    exact (h.sub ((continuous_const.mul h.matrix_trace).smul continuous_const)).norm.pow 2
  refine ⟨hf, ?_⟩
  rw [← htr]
  refine (integral_mono hf (checkerboardSpectator_energy_integrable es B) ?_).trans
    (checkerboardSpectator_energy_integral_le_trace es B hB)
  intro U
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [he]
  exact traceless_le _

end PEPSProofs.LowCorner
