import PEPSProofs.CheckerboardGraphSignedTilt

/-! Majorization and retained-row transport of the actual signed checkerboard term. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The absolute mixed term is dominated by half of its two normalized
local squares. The positive mixed denominator is shared by both squares. -/
theorem checkerboardSignedCubic_two_abs_le_squares (d m b' : ℂ) {z z₀ z' : ℝ}
    (hz : 0 ≤ z) (hz₀ : 0 ≤ z₀) :
    2 * |(d * conj m * b').re / (z * z₀ * z')| ≤
      Complex.normSq m / (z * z₀) + Complex.normSq (d * ((z' : ℂ)⁻¹ * b')) / (z * z₀) := by
  let v := d * ((z' : ℂ)⁻¹ * b')
  have hv : (d * conj m * b').re / z' = (conj m * v).re := by
    have h : conj m * v = ((z'⁻¹ : ℝ) : ℂ) * (d * conj m * b') := by
      dsimp only [v]
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
  have hbound : 2 * |(conj m * v).re| ≤ Complex.normSq m + Complex.normSq v := by
    have h := Complex.abs_re_le_norm (conj m * v)
    rw [norm_mul, Complex.norm_conj] at h
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    nlinarith [sq_nonneg (‖m‖ - ‖v‖)]
  rw [mul_comm (z * z₀) z', div_mul_eq_div_div, abs_div, abs_of_nonneg (mul_nonneg hz hz₀),
    ← mul_div_assoc, hv, ← add_div]
  exact div_le_div_of_nonneg_right hbound (mul_nonneg hz hz₀)


section Squares

open FrontierParseval (readRight)

variable {I R : Type*} [Fintype I] [Fintype R] {a a₀ b : ℕ}

/-- The two nonnegative terms paired by the mixed signed deletion cubic. -/
def checkerboardRectangularSignedSquares
    (g : Sample (Fin (a * b) × I)) (g₀ : Sample (Fin (a₀ * b) × I))
    (T T' T₀ : Matrix (I × R) (I × R) ℂ) (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix R R ℂ) :
    ℝ × ℝ :=
  let d := (deletionRowOutput (partialTraceRight (T - T')) g).trace
  let m := (deletionRowOutput (readRight (T - T') F) g * FrontierHaar.bathLift a H).trace
  let b' := (deletionRowOutput (readRight T' F) g * FrontierHaar.bathLift a H).trace
  let z := (deletionRowOutput (partialTraceRight T) g).trace.re
  let z' := (deletionRowOutput (partialTraceRight T') g).trace.re
  let z₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
  (Complex.normSq m / (z * z₀), Complex.normSq (d * ((z' : ℂ)⁻¹ * b')) / (z * z₀))

private theorem deletionRowOutput_trace_re_nonneg {k : ℕ} (B : Matrix I I ℂ) (hB : B.PosSemidef)
    (g : Sample (Fin k × I)) :
    0 ≤ (deletionRowOutput B g).trace.re := by
  classical
  have hP : (deletionRowOutput B g).PosSemidef :=
    (hB.mul_mul_conjTranspose_same (deletionGaussianRows g)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (Complex.nonneg_iff.mp hP.trace_nonneg).1

/-- Pointwise majorization for the actual row contractions. Since the
readout conventions totalize inverse at zero, PSD suffices for the bound. -/
theorem checkerboardRectangularSignedTerm_two_abs_le_squares
    (g : Sample (Fin (a * b) × I)) (g₀ : Sample (Fin (a₀ * b) × I))
    (T T' T₀ : Matrix (I × R) (I × R) ℂ) (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix R R ℂ)
    (hT : T.PosSemidef) (hT₀ : T₀.PosSemidef) :
    let sq := checkerboardRectangularSignedSquares g g₀ T T' T₀ H F
    2 * |checkerboardRectangularSignedTerm g g₀ T T' T₀ H F| ≤ sq.1 + sq.2 := by
  exact checkerboardSignedCubic_two_abs_le_squares _ _ _
    (deletionRowOutput_trace_re_nonneg _ hT.partialTraceRight g)
    (deletionRowOutput_trace_re_nonneg _ hT₀.partialTraceRight g₀)

/-- Integrability of the two squared local errors gives the integrability
premise for the exact mixed Haar identity. -/
theorem checkerboardRectangularSignedTerm_integrable_of_squares {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → Sample (Fin (a * b) × I)} {g₀ : Ω → Sample (Fin (a₀ * b) × I)}
    {T T' T₀ : Ω → Matrix (I × R) (I × R) ℂ} (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix R R ℂ)
    (hg : Measurable g) (hg₀ : Measurable g₀) (hT : Measurable T) (hT' : Measurable T')
    (hT₀ : Measurable T₀) (hP : ∀ᵐ z ∂μ, (T z).PosSemidef ∧ (T₀ z).PosSemidef)
    (h₁ : Integrable (fun z ↦ (checkerboardRectangularSignedSquares (g z) (g₀ z) (T z) (T' z) (T₀ z) H F).1) μ)
    (h₂ : Integrable (fun z ↦ (checkerboardRectangularSignedSquares (g z) (g₀ z) (T z) (T' z) (T₀ z) H F).2) μ) :
    Integrable (fun z ↦ checkerboardRectangularSignedTerm (g z) (g₀ z) (T z) (T' z) (T₀ z) H F) μ := by
  have hMeas := measurable_checkerboardRectangularSignedTerm H F hg hg₀ hT hT' hT₀
  refine ((h₁.add h₂).const_mul (1 / 2 : ℝ)).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [hP] with z hz
  have hBound := checkerboardRectangularSignedTerm_two_abs_le_squares (g z) (g₀ z)
    (T z) (T' z) (T₀ z) H F hz.1 hz.2
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  linarith only [hBound]

end Squares


section Whitening

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

private theorem deletionCoordinate_scale {J : Type*} [Fintype J] (u : J → ℝ≥0) (j : J) (g : Sample J) :
    coordinate j (deletionGaussianScale u g) =
      ((Real.sqrt (1 + (u j : ℝ)))⁻¹ : ℝ) * coordinate j g := by
  rw [coordinate_apply, coordinate_apply]
  simp only [deletionGaussianScale, WithLp.ofLp_toLp, Complex.ofReal_mul]
  ring

/-- Scaling the participating Gaussian rows by the common covariance
is exactly equivalent to whitening their one input coefficient. -/
theorem checkerboardSignedRowOutput_scale (u : I → ℝ≥0) (A : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    deletionRowOutput A (deletionGaussianScale (fun q : Fin k × I ↦ u q.2) g) =
      deletionRowOutput (checkerboardWhitenedInput (fun i ↦ (1 + (u i : ℝ))⁻¹) A) g := by
  let C := diagonal (fun i ↦ (Real.sqrt ((1 + (u i : ℝ))⁻¹) : ℂ))
  have hRows : deletionGaussianRows (deletionGaussianScale (fun q : Fin k × I ↦ u q.2) g) =
      deletionGaussianRows g * C := by
    ext r i
    simp only [deletionGaussianRows, C, Matrix.mul_diagonal, deletionCoordinate_scale, Real.sqrt_inv]
    exact mul_comm _ _
  have hC : Cᴴ = C := by
    simp [C, Matrix.diagonal_conjTranspose]
  simp only [deletionRowOutput, hRows, checkerboardWhitenedInput, Matrix.conjTranspose_mul, hC,
    Matrix.mul_assoc]
  rfl

private theorem signedGaussianRows_rotate (U : unitaryGroup I ℂ)
    (g : Sample (Fin k × I)) :
    deletionGaussianRows (gaussianRotateRows k U g) = deletionGaussianRows g * (U.valᴴ)ᵀ := by
  ext r i
  simp only [deletionGaussianRows, Matrix.mul_apply, Matrix.transpose_apply, coordinate_gaussianRotateRows]
  exact Fintype.sum_congr _ _ fun j ↦ mul_comm _ _

/-- The input eigenbasis acts only on the input coefficient. The transpose
accounts for the covariance convention of the actual row-channel readout. -/
theorem checkerboardSignedRowOutput_rotate (U : unitaryGroup I ℂ) (A : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    deletionRowOutput ((U.valᴴ * Aᵀ * U.val)ᵀ) (gaussianRotateRows k U g) =
      deletionRowOutput A g := by
  let W := U.valᵀ
  let G := deletionGaussianRows g
  have hAdj : (U.valᴴ)ᵀ = Wᴴ := rfl
  have hW : Wᴴ * W = 1 := by
    rw [← hAdj, show W = U.valᵀ from rfl, ← Matrix.transpose_mul,
      show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.transpose_one]
  have hA : (U.valᴴ * Aᵀ * U.val)ᵀ = W * A * Wᴴ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAdj, W, Matrix.mul_assoc]
  rw [deletionRowOutput, deletionRowOutput, signedGaussianRows_rotate, hA, hAdj,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change (k : ℝ)⁻¹ • ((G * Wᴴ) * (W * A * Wᴴ) * (W * Gᴴ)) = (k : ℝ)⁻¹ • (G * A * Gᴴ)
  congr 1
  calc
    _ = G * (Wᴴ * W) * A * (Wᴴ * W) * Gᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one, Matrix.mul_one]

end Whitening


section PhysicalBlock

variable {I : Type*} [Fintype I] [DecidableEq I] {p k : ℕ}

private def physicalIndex (I : Type*) (p k : ℕ) :
    Fin p × (Fin k × I) ≃ Fin k × (I × Fin p) :=
  (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)

/-- The block-diagonal eigenbasis on the shared root sample. -/
def checkerboardSignedPhysicalUnitary (U : Fin p → unitaryGroup I ℂ) :
    unitaryGroup (I × Fin p) ℂ := by
  refine ⟨Matrix.blockDiagonal (fun u ↦ (U u).val), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext u
  exact Unitary.coe_mul_star_self (U u)

/-- Restrict the common physical-block eigenbasis to the prescribed outcome. -/
def checkerboardSignedSpectralBlock (s : Fin p) (g : Sample (Fin k × (I × Fin p))) :
    Sample (Fin k × I) :=
  closedRowBlock s (reindexSample (physicalIndex I p k).symm g)

omit [DecidableEq I] in
theorem checkerboardSignedSpectralBlock_measurePreserving (s : Fin p) :
    MeasurePreserving (checkerboardSignedSpectralBlock (I := I) (k := k) s)
      (law (Fin k × (I × Fin p))) (law (Fin k × I)) :=
  (closedRowBlock_measurePreserving s).comp (reindexSample_measurePreserving _)

omit [DecidableEq I] in
private theorem coordinate_checkerboardSignedSpectralBlock (s : Fin p)
    (g : Sample (Fin k × (I × Fin p))) (q : Fin k × I) :
    coordinate q (checkerboardSignedSpectralBlock s g) = coordinate (q.1, q.2, s) g := by
  rw [checkerboardSignedSpectralBlock, coordinate_closedRowBlock, coordinate_reindexSample]
  rfl

private theorem sample_eq_of_coordinate_eq {J : Type*} [Fintype J] {g h : Sample J}
    (hCoord : ∀ j, coordinate j g = coordinate j h) : g = h := by
  apply QICLean.HaarProjection.sampleEquiv.injective
  ext j
  have hEq (u : Sample J) :
      coordinate j u = ((Real.sqrt 2 : ℂ)⁻¹) * (QICLean.HaarProjection.sampleEquiv u) j := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (QICLean.HaarProjection.coordinate_eq u) j
  have hConst : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_left_cancel₀ hConst (by rw [← hEq g, ← hEq h, hCoord])

omit [DecidableEq I] in
/-- Diagonal scaling of the full tilted tensor restricts to the exact
same scaling on each participating row. -/
theorem checkerboardSignedSpectralBlock_scale (u : I × Fin p → ℝ≥0) (s : Fin p)
    (g : Sample (Fin k × (I × Fin p))) :
    checkerboardSignedSpectralBlock s (deletionGaussianScale (fun q : Fin k × (I × Fin p) ↦ u q.2) g) =
      deletionGaussianScale (fun q : Fin k × I ↦ u (q.2, s)) (checkerboardSignedSpectralBlock s g) := by
  apply sample_eq_of_coordinate_eq
  intro q
  simp only [coordinate_checkerboardSignedSpectralBlock, deletionCoordinate_scale]

/-- After one simultaneous eigenbasis change of the shared Gaussian sample,
its selected block equals rotating the original selected sample alone. -/
theorem checkerboardSignedSpectralBlock_rotate (U : Fin p → unitaryGroup I ℂ) (s : Fin p)
    (g : Sample (Fin p × (Fin k × I))) :
    checkerboardSignedSpectralBlock s
        (gaussianRotateRows k (checkerboardSignedPhysicalUnitary U)
          (reindexSample (physicalIndex I p k) g)) =
      gaussianRotateRows k (U s) (closedRowBlock s g) := by
  apply sample_eq_of_coordinate_eq
  rintro ⟨r, i⟩
  rw [coordinate_checkerboardSignedSpectralBlock, coordinate_gaussianRotateRows,
    coordinate_gaussianRotateRows, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp only [Matrix.conjTranspose_apply, checkerboardSignedPhysicalUnitary, Matrix.blockDiagonal_apply,
      coordinate_closedRowBlock, coordinate_reindexSample]
    rfl
  · intro u _ hu
    simp [Matrix.conjTranspose_apply, checkerboardSignedPhysicalUnitary, Matrix.blockDiagonal_apply, hu]

end PhysicalBlock


section SpectatorBasis

open FrontierParseval (readRight readRight_one)

variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] {p k : ℕ}

/-- Change only the incoming Gaussian basis, leaving every spectator
register unchanged. -/
def checkerboardSignedSpectatorBasisInput (U : unitaryGroup I ℂ)
    (T : Matrix (I × R) (I × R) ℂ) : Matrix (I × R) (I × R) ℂ :=
  Matrix.tensorMapId
    ((mulRightLinearMap I ℂ (U.valᵀ)ᴴ).comp (mulLeftLinearMap I ℂ U.valᵀ)) T

private theorem checkerboardSignedSpectatorBasisInput_eq_kronecker (U : unitaryGroup I ℂ)
    (T : Matrix (I × R) (I × R) ℂ) :
    checkerboardSignedSpectatorBasisInput U T =
      (U.valᵀ ⊗ₖ (1 : Matrix R R ℂ)) * T * (U.valᵀ ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [checkerboardSignedSpectatorBasisInput, Matrix.tensorMapId_apply]
  change (U.valᵀ * Matrix.bipartiteSlice T r s * (U.valᵀ)ᴴ) i j = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  simp [Matrix.bipartiteSlice]

theorem checkerboardSignedSpectatorBasisInput_posSemidef (U : unitaryGroup I ℂ)
    (T : Matrix (I × R) (I × R) ℂ) (hT : T.PosSemidef) :
    (checkerboardSignedSpectatorBasisInput U T).PosSemidef := by
  rw [checkerboardSignedSpectatorBasisInput_eq_kronecker]
  exact hT.mul_mul_conjTranspose_same _

omit [DecidableEq R] in
/-- Extracting an actual spectator probe commutes with this incoming
basis change. -/
theorem checkerboardSignedSpectatorBasisInput_readRight (U : unitaryGroup I ℂ)
    (T : Matrix (I × R) (I × R) ℂ) (F : Matrix R R ℂ) :
    readRight (checkerboardSignedSpectatorBasisInput U T) F =
      (U.valᴴ * (readRight T F)ᵀ * U.val)ᵀ := by
  rw [checkerboardSignedSpectatorBasisInput, FrontierFive.Cut.readRight_tensorMapId]
  change U.valᵀ * readRight T F * (U.valᵀ)ᴴ = _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rfl

theorem checkerboardSignedSpectatorBasisInput_partialTrace (U : unitaryGroup I ℂ)
    (T : Matrix (I × R) (I × R) ℂ) :
    partialTraceRight (checkerboardSignedSpectatorBasisInput U T) =
      (U.valᴴ * (partialTraceRight T)ᵀ * U.val)ᵀ := by
  simpa only [readRight_one] using
    checkerboardSignedSpectatorBasisInput_readRight U T (1 : Matrix R R ℂ)

omit [DecidableEq R] in
/-- The actual spectator row coefficient is unchanged when both the
fresh input matrix and the same retained Gaussian block are rotated. -/
theorem checkerboardSignedSpectralBlock_readRight_transport
    (U : Fin p → unitaryGroup I ℂ) (s : Fin p) (T : Matrix (I × R) (I × R) ℂ)
    (F : Matrix R R ℂ) (g : Sample (Fin p × (Fin k × I))) :
    let v := checkerboardSignedSpectralBlock s
      (gaussianRotateRows k (checkerboardSignedPhysicalUnitary U)
        (reindexSample (physicalIndex I p k) g))
    deletionRowOutput (readRight (checkerboardSignedSpectatorBasisInput (U s) T) F) v =
      deletionRowOutput (readRight T F) (closedRowBlock s g) := by
  intro v
  dsimp only [v]
  rw [checkerboardSignedSpectralBlock_rotate, checkerboardSignedSpectatorBasisInput_readRight]
  exact checkerboardSignedRowOutput_rotate (U s) (readRight T F) (closedRowBlock s g)

omit [DecidableEq R] in
/-- The coordinate energy in the Wick estimate is invariant under
the fresh input basis change. -/
theorem checkerboardSignedSpectatorBasisInput_readRight_frobenius
    (U : unitaryGroup I ℂ) (T : Matrix (I × R) (I × R) ℂ) (F : Matrix R R ℂ) :
    frobeniusNormSq (readRight (checkerboardSignedSpectatorBasisInput U T) F) =
      frobeniusNormSq (readRight T F) := by
  rw [checkerboardSignedSpectatorBasisInput_readRight]
  let A := readRight T F
  have hU : U.val ∈ unitaryGroup I ℂ := U.prop
  have hU' : U.valᴴ ∈ unitaryGroup I ℂ := by
    exact (star U).prop
  calc
    _ = frobeniusNormSq (U.valᴴ * Aᵀ * U.val) := by
      simp only [A, frobeniusNormSq, Matrix.frobenius_norm_transpose]
    _ = frobeniusNormSq Aᵀ := by
      rw [frobeniusNormSq_mul_unitary _ U.val hU, frobeniusNormSq_unitary_mul _ Aᵀ hU']
    _ = _ := by simp only [A, frobeniusNormSq, Matrix.frobenius_norm_transpose]

/-- The actual positive reference and the signed cavity difference have
the same traces in the new fresh-input basis. -/
theorem checkerboardSignedSpectatorBasisInput_trace (U : unitaryGroup I ℂ)
    (T : Matrix (I × R) (I × R) ℂ) :
    (checkerboardSignedSpectatorBasisInput U T).trace = T.trace := by
  rw [← Matrix.trace_partialTraceRight (checkerboardSignedSpectatorBasisInput U T),
    checkerboardSignedSpectatorBasisInput_partialTrace, Matrix.trace_transpose, Matrix.trace_mul_cycle,
    show U.val * U.valᴴ = 1 by exact Unitary.coe_mul_star_self U,
    Matrix.one_mul, Matrix.trace_transpose, Matrix.trace_partialTraceRight]

theorem checkerboardSignedSpectralBlock_partialTrace_transport
    (U : Fin p → unitaryGroup I ℂ) (s : Fin p) (T : Matrix (I × R) (I × R) ℂ)
    (g : Sample (Fin p × (Fin k × I))) :
    let v := checkerboardSignedSpectralBlock s
      (gaussianRotateRows k (checkerboardSignedPhysicalUnitary U)
        (reindexSample (physicalIndex I p k) g))
    deletionRowOutput (partialTraceRight (checkerboardSignedSpectatorBasisInput (U s) T)) v =
      deletionRowOutput (partialTraceRight T) (closedRowBlock s g) := by
  simpa only [readRight_one] using
    checkerboardSignedSpectralBlock_readRight_transport U s T (1 : Matrix R R ℂ) g

end SpectatorBasis

section TiltedWick

open FrontierHaar (BoundaryIndex BoundarySample BoundaryDirection boundaryHaar boundaryFactor)

variable {I : Type*} [Fintype I] [DecidableEq I] {D p k : ℕ} [NeZero k]
variable (es : List (FrontierHaar.Endpoint D))

/-- The fixed-ray cubic in the shared spectral sample, keeping the physical
blocks that occur in the full baseline denominator. -/
def checkerboardSignedSpectralCubic (u : I × Fin p → ℝ≥0) (s : Fin p)
    (Δ : Matrix I I ℂ) (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) : ℂ :=
  ∑ a : BoundaryDirection es, ∫ g : Sample (Fin k × (I × Fin p)),
    let v := checkerboardSignedSpectralBlock s (deletionGaussianScale (fun q : Fin k × (I × Fin p) ↦ u q.2) g)
    (deletionRowOutput Δ v).trace *
      (Matrix.tracelessPart (deletionRowOutput (checkerboardSpectatorCoefficient es A U a) v) *
        Matrix.tracelessPart (deletionRowOutput (checkerboardSpectatorCoefficient es B U a) v)).trace
      ∂law (Fin k × (I × Fin p))

set_option maxHeartbeats 1500000 in
/-- The fixed-covariance Wick–Haar bound applies directly to a selected
block of the tilted, shared full sample. The unused rows contribute
through the joint Laplace log derivative `S`. -/
theorem checkerboardSignedWick_spectralBlock_bound (u : I × Fin p → ℝ≥0) (s : Fin p)
    (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (hB : B.PosSemidef)
    (S : ℝ) (hS : (k : ℝ) * ∑ i : I, (1 - (1 + (u (i, s) : ℝ))⁻¹) ≤ S) :
    let c (i : I) := (1 + (u (i, s) : ℝ))⁻¹
    let M := checkerboardSignedSpectralCubic (k := k) es u s Δ A B
    Integrable M (boundaryHaar es) ∧
      ‖∫ U, M U ∂boundaryHaar es‖ ≤ (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (∫ U, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es A U a)
            ∂boundaryHaar es) * (Real.sqrt (boundaryFactor es) *
              (checkerboardWhitenedInput c (partialTraceRight B)).trace.re))) := by
  intro c M
  let A₀ := checkerboardWhitenedInput c Δ
  let A' (U : BoundarySample es) (a : BoundaryDirection es) :=
    checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es A U a)
  let B' (U : BoundarySample es) (a : BoundaryDirection es) :=
    checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es B U a)
  let M' (U : BoundarySample es) := ∑ a, ∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput (A' U a) g) *
        Matrix.tracelessPart (deletionRowOutput (B' U a) g)).trace ∂law (Fin k × I)
  have hM : M = M' := by
    funext U
    change checkerboardSignedSpectralCubic (k := k) es u s Δ A B U = M' U
    unfold checkerboardSignedSpectralCubic M'
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hRow (C : Matrix I I ℂ) (g : Sample (Fin k × (I × Fin p))) :
        deletionRowOutput C (checkerboardSignedSpectralBlock s
          (deletionGaussianScale (fun q : Fin k × (I × Fin p) ↦ u q.2) g)) =
        deletionRowOutput (checkerboardWhitenedInput c C) (checkerboardSignedSpectralBlock s g) := by
      rw [checkerboardSignedSpectralBlock_scale]
      exact checkerboardSignedRowOutput_scale (fun i ↦ u (i, s)) C (checkerboardSignedSpectralBlock s g)
    simp_rw [hRow]
    let f (g : Sample (Fin k × I)) :=
      (deletionRowOutput A₀ g).trace *
        (Matrix.tracelessPart (deletionRowOutput (A' U a) g) *
          Matrix.tracelessPart (deletionRowOutput (B' U a) g)).trace
    let ν := law (Fin k × (I × Fin p))
    let R := checkerboardSignedSpectralBlock (k := k) (I := I) s
    change (∫ g, f (R g) ∂ν) = ∫ g, f g ∂law (Fin k × I)
    have hR := checkerboardSignedSpectralBlock_measurePreserving (I := I) (k := k) s
    have hMeas : AEStronglyMeasurable f (Measure.map R ν) := by
      rw [hR.map_eq]
      exact (checkerboard_signedWick_integrable_and_eq (k := k) A₀ (A' U a) (B' U a)).1.aestronglyMeasurable
    simpa only [hR.map_eq] using (integral_map hR.aemeasurable hMeas).symm
  have hc₀ (i : I) : 0 ≤ c i := by dsimp only [c]; positivity
  have hc₁ (i : I) : c i ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (NNReal.coe_nonneg _))
  rw [hM]
  exact checkerboardSignedWick_ray_spectator_bound es c Δ hΔ htrace A B hB hc₀ hc₁ S hS

end TiltedWick

end PEPSProofs.ReadoutBorn
