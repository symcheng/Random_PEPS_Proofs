import PEPSProofs.ReadoutWickPhysical
import PEPSProofs.GraphGaussian

/-! The centered Wick formula for the actual pair of physical rows at a readout site. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs.ReadoutBorn

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- One entry of a weighted Gaussian site Gram with its mean subtracted. -/
noncomputable def wickWeightedSitePair (w : Fin 2 → ℝ) (i j : I) (x : Sample (Fin 2 × I)) : ℂ :=
  ∑ s, (w s : ℂ) * wickCenteredPair (s, i) (s, j) x

private theorem wickWeightedProduct_expand (w : J → Fin 2 → ℝ) (a b : J → I)
    (x : Sample (Fin 2 × I)) :
    (∏ j, wickWeightedSitePair (w j) (a j) (b j) x) =
      ∑ s : J → Fin 2, ((∏ j, w j (s j) : ℝ) : ℂ) *
        ∏ j, wickCenteredPair (s j, a j) (s j, b j) x := by
  unfold wickWeightedSitePair
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem wickWeightedProduct_integrable (w : J → Fin 2 → ℝ) (a b : J → I) :
    Integrable (fun x ↦ ∏ j, wickWeightedSitePair (w j) (a j) (b j) x) (law (Fin 2 × I)) := by
  simp_rw [wickWeightedProduct_expand w a b]
  exact integrable_finsetSum _ fun s _ ↦
    (wickCenteredProduct_integrable (fun j ↦ (s j, a j)) (fun j ↦ (s j, b j))).const_mul _

omit [Fintype I] in
private theorem wickDelta_prod (s t : Fin 2) (i j : I) :
    wickDelta (s, i) (t, j) = wickDelta s t * wickDelta i j := by
  unfold wickDelta
  by_cases e : t = s <;> by_cases h : j = i <;> simp [Prod.ext_iff, e, h]

omit [Fintype I] [DecidableEq J] in
private theorem wickMatchingWeight_split (a b : J → I) (s : J → Fin 2) (π : Equiv.Perm J) :
    wickMatchingWeight (fun j ↦ (s j, a j)) (fun j ↦ (s j, b j)) π =
      (if ∀ j, s (π j) = s j then (1 : ℂ) else 0) * wickMatchingWeight a b π := by
  unfold wickMatchingWeight
  simp_rw [wickDelta_prod]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [wickDelta, Fintype.prod_ite_zero, Finset.prod_const_one]

/-- Every moved Wick permutation contributes its exact physical factor, multiplied
by the virtual-coordinate contraction. -/
theorem wickWeightedProduct_moment (w : J → Fin 2 → ℝ) (a b : J → I) :
    (∫ x, ∏ j, wickWeightedSitePair (w j) (a j) (b j) x ∂law (Fin 2 × I)) =
      ∑ π : Equiv.Perm J, if π.support = Finset.univ then
        (wickMixedPhysicalFactor w π : ℂ) * wickMatchingWeight a b π else 0 := by
  classical
  simp_rw [wickWeightedProduct_expand w a b]
  rw [integral_finsetSum _ (fun s _ ↦ (wickCenteredProduct_integrable
    (fun j ↦ (s j, a j)) (fun j ↦ (s j, b j))).const_mul _)]
  simp_rw [integral_const_mul, wickCenteredProduct_moment, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π.support = Finset.univ
  · simp only [hπ, ite_true, wickMatchingWeight_split, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    unfold wickMixedPhysicalFactor
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  · simp [hπ]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The abstract weighted site pair is precisely the centered Gram entry of the
original graph Gaussian sample in native incident-edge coordinates. -/
theorem wickWeightedSitePair_eq_centeredGram (x : gaussianGraphSamples G D 2)
    (w : V → Fin 2 → ℝ) (v : V) (hw : ∑ s, w v s = 1) (i j : SiteIndex G D v) :
    wickWeightedSitePair (w v) (Fintype.equivFin _ i) (Fintype.equivFin _ j) (x v) =
      weightedGram (gaussianGraphRows x) w v i j - (1 : Matrix _ _ ℂ) i j := by
  unfold wickWeightedSitePair wickCenteredPair weightedGram gaussianGraphRows
  simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply]
  have he := congrArg (fun t : ℝ ↦ (t : ℂ)) hw
  simp only [Complex.ofReal_sum, Complex.ofReal_one] at he
  have hdelta (s : Fin 2) : wickDelta (s, Fintype.equivFin _ i) (s, Fintype.equivFin _ j) =
      if i = j then (1 : ℂ) else 0 := by
    simp [wickDelta, Prod.ext_iff, eq_comm]
  simp_rw [hdelta]
  rw [← Finset.sum_mul, he, one_mul]

theorem wickWeightedSitePair_eq_native (x : gaussianGraphSamples G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (v : V) (i j : SiteIndex G D v) :
    wickWeightedSitePair (effectWeight q h v) (Fintype.equivFin _ i) (Fintype.equivFin _ j) (x v) =
      weightedGram (gaussianGraphRows x) (effectWeight q h) v i j - (1 : Matrix _ _ ℂ) i j :=
  wickWeightedSitePair_eq_centeredGram x _ v (sum_effectWeight q h v) i j

end PEPSProofs.ReadoutBorn
