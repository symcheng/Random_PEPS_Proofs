import PEPSProofs.CheckerboardSevenRetainedInvariant

/-! Conditional Gaussian white block with all spectator coefficients retained. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D n : ℕ} {J : Type*} [Fintype J]

abbrev Draw (D n : ℕ) := Sample (Fin n × Leg D)

/-- Flatten the unretained indices, keeping the white physical row
and its marked edge as a single unitary space. -/
def rows (x : Draw D n) : Matrix (Leg D) (Fin n) ℂ :=
  fun i k ↦ coordinate (k, i) x

theorem continuous_rows : Continuous (rows (D := D) (n := n)) := by
  refine continuous_matrix fun i k ↦ ?_
  simp only [rows, coordinate_apply]
  fun_prop

theorem rows_rotate (U : Rotation D) (x : Draw D n) :
    rows (gaussianRotateRows n U x) = U.valᴴ * rows x := by
  ext i j
  exact coordinate_gaussianRotateRows U x j i

/-- The Gram on the unretained indices, including all off-diagonal
entries. A split on these indices can depend on this entire matrix. -/
def dataGram (x : Draw D n) : Matrix (Fin n) (Fin n) ℂ :=
  (rows x)ᴴ * rows x

theorem continuous_dataGram : Continuous (dataGram (D := D) (n := n)) := by
  unfold dataGram
  have hr := continuous_rows (D := D) (n := n)
  fun_prop

theorem dataGram_rotate (U : Rotation D) (x : Draw D n) :
    dataGram (gaussianRotateRows n U x) = dataGram x := by
  unfold dataGram
  rw [rows_rotate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc U.val,
    show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mul]

/-- The other tensor in a dimer, fixed inputs, and the purifying
indices are absorbed into the columns of C. -/
def block (C : Matrix (Fin n) J ℂ) (x : Draw D n) : State D :=
  (rows x * C) * (rows x * C)ᴴ

theorem block_pos (C : Matrix (Fin n) J ℂ) (x : Draw D n) :
    (block C x).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

theorem block_rotate (C : Matrix (Fin n) J ℂ) (U : Rotation D) (x : Draw D n) :
    block C (gaussianRotateRows n U x) = U.valᴴ * block C x * U.val := by
  unfold block
  rw [rows_rotate]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem block_trace (C : Matrix (Fin n) J ℂ) (x : Draw D n) :
    (block C x).trace = (Cᴴ * dataGram x * C).trace := by
  unfold block dataGram
  rw [trace_mul_comm, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem measurable_contraction {I K Ω : Type*} [Fintype I] [Fintype K] [MeasurableSpace Ω]
    {A : Ω → Matrix I K ℂ} {C : Ω → Matrix K J ℂ} (hA : Measurable A) (hC : Measurable C) :
    Measurable (fun x ↦ (A x * C x) * (A x * C x)ᴴ) := by
  have h (i : I) (j : J) : Measurable (fun x ↦ (A x * C x) i j) := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦
      hA.eval_matrix.mul hC.eval_matrix
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  change Measurable (fun x ↦ ∑ k, (A x * C x) i k * star ((A x * C x) j k))
  exact Finset.measurable_fun_sum _ fun k _ ↦ (h i k).mul (continuous_star.measurable.comp (h j k))

theorem measurable_block {C : Bond n → Matrix (Fin n) J ℂ} (hC : Measurable C) :
    Measurable (fun x : Draw D n ↦ block (C (dataGram x)) x) :=
  measurable_contraction continuous_rows.measurable (hC.comp continuous_dataGram.measurable)

/-- A Gaussian draw, a contraction selected from the unretained Gram,
and a continuation allowed to depend on that same Gram. The right
side replaces only the virtual density by an independent sample. -/
theorem gaussian_block {C : Bond n → Matrix (Fin n) J ℂ} (hC : Measurable C)
    {F : Bond n → Bond D → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hc : ∀ x : Draw D n, ConvexTest (F (dataGram x))) :
    (∫⁻ x : Draw D n, F (dataGram x) (partialTraceLeft (block (C (dataGram x)) x))
      ∂law (Fin n × Leg D)) ≤
    ∫⁻ x : Draw D n, ∫⁻ y, F (dataGram x)
      ((block (C (dataGram x)) x).trace.re • donorDensity y) ∂law (Leg D)
        ∂law (Fin n × Leg D) := by
  have hm : Measurable (Function.uncurry (fun x : Draw D n ↦ F (dataGram x))) :=
    hF.comp ((continuous_dataGram.measurable.comp measurable_fst).prodMk measurable_snd)
  refine transfer (measurable_block hC) (Filter.Eventually.of_forall fun x ↦ block_pos _ x)
    hm (Filter.Eventually.of_forall hc) (fun U ↦ gaussianRotateRows n U)
    (gaussianRotateRows_measurePreserving n) ?_ ?_
  · intro U
    exact Filter.Eventually.of_forall fun x ↦ by rw [dataGram_rotate, block_rotate]
  · intro U
    exact Filter.Eventually.of_forall fun x ↦ by rw [dataGram_rotate]

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
