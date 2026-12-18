import PEPSProofs.CheckerboardSignedRate
import PEPSProofs.CheckerboardCurveSite

/-! Recover the original signed sum by rotating the rows of the freshly resampled root. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierTracelessBasis (Direction numberedObservable)
open FrontierParseval (readRight)
open scoped ComplexConjugate
open TopologicalSpace

variable {I J L Ω : Type*} [Fintype I] [Fintype J] [Fintype L]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a a₀ b o : ℕ}

theorem cbSigned_root_rotate {g v : Sample (Fin (a * b) × I)} {g₀ v₀ : Sample (Fin (a₀ * b) × I)}
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (H : Matrix (Fin b) (Fin b) ℂ)
    (F : Matrix J J ℂ) (W : unitaryGroup (Fin (a * b)) ℂ)
    (hr : cbCurveRead (partialTraceRight T₀) v₀ = cbCurveRead (partialTraceRight T₀) g₀)
    (he : ∀ A, deletionRowOutput A v = W.valᴴ * deletionRowOutput A g * W.val) :
    checkerboardRootHaarRectangularTerm g g₀ T T' T₀ H F W =
      checkerboardRectangularSignedTerm v v₀ T T' T₀ H F := by
  have ht (A : Matrix I I ℂ) : (deletionRowOutput A v).trace = (deletionRowOutput A g).trace := by
    rw [he, Matrix.trace_mul_cycle, show W.val * W.valᴴ = 1 from Unitary.coe_mul_star_self W,
      Matrix.one_mul]
  unfold cbCurveRead at hr
  simp only [checkerboardRootHaarRectangularTerm, checkerboardRectangularSignedTerm, ht, hr]
  simp only [checkerboardRootHaarReadout_eq_conjugated, he]

def cbSigned_rect (g : Sample (Fin (a * 6 ^ o) × I)) (g₀ : Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ) : ℝ :=
  ∑ j, ∑ i : Fin o → Direction 6,
    checkerboardRectangularSignedTerm g g₀ T T' T₀ (numberedObservable i) (F j)

def cbSigned_center [NeZero (a * 6 ^ o)] (g : Sample (Fin (a * 6 ^ o) × I)) (g₀ : Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ) : ℝ :=
  (∑ j, cbSigned_cubic (partialTraceRight (T - T')) (readRight (T - T') (F j))
    (readRight T' (F j)) g).re /
    (cbCurveRead (partialTraceRight T) g * cbCurveRead (partialTraceRight T₀) g₀ *
      cbCurveRead (partialTraceRight T') g)

def cbSigned_twirl (g : Sample (Fin (a * 6 ^ o) × I)) (g₀ : Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ)
    (W : unitaryGroup (Fin (a * 6 ^ o)) ℂ) : ℝ :=
  ∑ j, ∑ i : Fin o → Direction 6,
    checkerboardRootHaarRectangularTerm g g₀ T T' T₀ (numberedObservable i) (F j) W

theorem cbSigned_twirl_mean [NeZero (a * 6 ^ o)] (ho : 0 < o) (hk : 1 < a * 6 ^ o)
    (g : Sample (Fin (a * 6 ^ o) × I)) (g₀ : Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ)
    (ht : T.PosSemidef) (ht' : T'.PosSemidef) (hf : ∀ j, (F j).IsHermitian) :
    (∫ W, cbSigned_twirl g g₀ T T' T₀ F W ∂unitaryHaar (Fin (a * 6 ^ o))) =
      ((a : ℝ) * 35 ^ o / (((a * 6 ^ o : ℕ) : ℝ) ^ 2 - 1)) * cbSigned_center g g₀ T T' T₀ F := by
  have hh (j) := checkerboardRootHaar_rectangular_signed_sum (D := 6) ho hk g g₀ T T' T₀ ht ht' (F j) (hf j)
  unfold cbSigned_twirl cbSigned_center
  refine (integral_finsetSum _ ?_).trans ?_
  · exact fun j _ ↦ (hh j).1
  rw [Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_div_assoc]
  rw [← show ((6 ^ 2 - 1 : ℕ) : ℝ) = 35 by norm_num]
  exact (hh j).2

theorem cbSigned_readout_continuous {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun W ↦ checkerboardRootHaarReadout X H W) := by
  simp only [checkerboardRootHaarReadout, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (continuous_finsetSum _ fun l _ ↦ (TensorPower.continuous_unitary_apply _ j l).mul
      continuous_const).mul (TensorPower.continuous_unitary_apply _ i k).star)

theorem cbSigned_twirl_continuous (g : Sample (Fin (a * 6 ^ o) × I)) (g₀ : Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ) :
    Continuous (cbSigned_twirl g g₀ T T' T₀ F) := by
  unfold cbSigned_twirl
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦ ?_
  unfold checkerboardRootHaarRectangularTerm
  refine Continuous.div_const (Complex.continuous_re.comp ?_) _
  exact (continuous_const.mul (cbSigned_readout_continuous _ _).star).mul
    (cbSigned_readout_continuous _ _)

theorem cbSigned_root_average [NeZero (a * 6 ^ o)] (ho : 0 < o) (hk : 1 < a * 6 ^ o)
    (g : Ω → Sample (Fin (a * 6 ^ o) × I)) (g₀ : Ω → Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Ω → Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ)
    (ht : ∀ z, (T z).PosSemidef) (ht' : ∀ z, (T' z).PosSemidef)
    (hF : ∀ j, (F j).IsHermitian) {w : ℝ} {f : Ω → ℝ}
    (hf : Measurable f) (hi : Integrable f μ)
    (he : ∀ z, f z = w * cbSigned_rect (g z) (g₀ z) (T z) (T' z) (T₀ z) F)
    (hr : ∀ W : unitaryGroup (Fin (a * 6 ^ o)) ℂ,
      ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ ∀ z,
        T (R z) = T z ∧ T' (R z) = T' z ∧ T₀ (R z) = T₀ z ∧
        cbCurveRead (partialTraceRight (T₀ z)) (g₀ (R z)) =
          cbCurveRead (partialTraceRight (T₀ z)) (g₀ z) ∧
        ∀ A, deletionRowOutput A (g (R z)) = W.valᴴ * deletionRowOutput A (g z) * W.val) :
    (∫ z, f z ∂μ) = w * ((a : ℝ) * 35 ^ o / (((a * 6 ^ o : ℕ) : ℝ) ^ 2 - 1)) *
      ∫ z, cbSigned_center (g z) (g₀ z) (T z) (T' z) (T₀ z) F ∂μ := by
  let K := Fin (a * 6 ^ o)
  let _ : MetrizableSpace (Matrix K K ℂ) := inferInstanceAs (MetrizableSpace (K → K → ℂ))
  let _ : MetrizableSpace (unitaryGroup K ℂ) :=
    MetrizableSpace.subtype (unitaryGroup K ℂ : Set (Matrix K K ℂ))
  let q := fun W z ↦ w * cbSigned_twirl (g z) (g₀ z) (T z) (T' z) (T₀ z) F W
  have hc (z) : Continuous (fun W ↦ q W z) :=
    continuous_const.mul (cbSigned_twirl_continuous _ _ _ _ _ _)
  have hp (W) : ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ q W = f ∘ R := by
    obtain ⟨R, hR, hh⟩ := hr W
    refine ⟨R, hR, funext fun z ↦ ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hh z
    rw [Function.comp_apply, he, h₁, h₂, h₃]
    refine congrArg (w * ·) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    exact cbSigned_root_rotate _ _ _ _ _ W h₄ h₅
  rw [← (cbWard_average_preserving (unitaryHaar K) hf hi hc hp).2]
  dsimp only [q, K]
  simp_rw [integral_const_mul, cbSigned_twirl_mean ho hk _ _ _ _ _ _ (ht _) (ht' _) hF]
  rw [integral_const_mul, mul_assoc]

theorem cbSigned_rect_measurable (g : Ω → Sample (Fin (a * 6 ^ o) × I)) (g₀ : Ω → Sample (Fin (a₀ * 6 ^ o) × I))
    (T T' T₀ : Ω → Matrix (I × J) (I × J) ℂ) (F : L → Matrix J J ℂ)
    (hg : Measurable g) (hg₀ : Measurable g₀) (ht : Measurable T) (ht' : Measurable T')
    (ht₀ : Measurable T₀) :
    Measurable (fun z ↦ cbSigned_rect (g z) (g₀ z) (T z) (T' z) (T₀ z) F) := by
  unfold cbSigned_rect
  exact Finset.measurable_fun_sum _ fun j _ ↦ Finset.measurable_fun_sum _ fun i _ ↦
    measurable_checkerboardRectangularSignedTerm _ _ hg hg₀ ht ht' ht₀

end PEPSProofs.ReadoutBorn
