import PEPSProofs.ReadoutWick
import PEPSProofs.CheckerboardSevenOpenSite

/-! Keep integrability and the exact entrywise mean together during the finite cut contraction. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS
open PEPSProofs.FrontierFive.Cut
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasMean (μ : Measure X) (f : X → E) (a : E) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = a

theorem sum_mean {I : Type*} [Fintype I] {f : X → I → E} {a : I → E}
    (h : ∀ i, HasMean μ (fun x ↦ f x i) (a i)) :
    HasMean μ (fun x ↦ ∑ i, f x i) (∑ i, a i) := by
  have hi (i : I) (_ : i ∈ Finset.univ) := (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).2

theorem re_mean {f : X → ℂ} {a : ℂ} (h : HasMean μ f a) :
    HasMean μ (fun x ↦ (f x).re) a.re := by
  exact ⟨h.1.re, (integral_re h.1).trans (congrArg Complex.re h.2)⟩

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V}

theorem root_mean (h : V → Option (Fin 2)) (i j : SiteIndex G D v)
    (y : gaussianGraphOutsideSamples G D 2 v) :
    HasMean (gaussianGraphSiteLaw G D 2 v)
      (fun x ↦ activeGram (weightedRows (gaussianGraphRows
        ((gaussianGraphSplit G D 2 v).symm (y,x))) (effectWeight 0 h)) v i j)
      ((1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) i j) := by
  let a (s : Fin 2) (k : SiteIndex G D v) : Index G D v := (s,Fintype.equivFin _ k)
  have H (s : Fin 2) : HasMean (law (Index G D v))
      (fun x ↦ (effectWeight 0 h v s : ℂ) * (coordinate (a s i) x * conj (coordinate (a s j) x)))
      ((effectWeight 0 h v s : ℂ) * delta (a s i) (a s j)) := by
    refine ⟨((memLp_coordinate_mul_conj (a s i) (a s j)).integrable (by norm_num)).const_mul _, ?_⟩
    rw [integral_const_mul, integral_coordinate_mul_conj]
  simp only [activeGram_weightedRows _ _ (effectWeight_nonneg le_rfl zero_le_one h),
    weightedGram, Matrix.of_apply, gaussianGraphRows, gaussianGraphSplit, splitFreshVertex_symm_root]
  convert sum_mean (f := fun x s ↦ (effectWeight 0 h v s : ℂ) *
    (coordinate (a s i) x * conj (coordinate (a s j) x))) H using 1
  · rfl
  by_cases hij : i = j <;> simp [a, delta, hij, Matrix.one_apply]
  simpa using congrArg Complex.ofReal (sum_effectWeight 0 h v).symm

end PEPSProofs.ReadoutBorn.SevenBoundary
