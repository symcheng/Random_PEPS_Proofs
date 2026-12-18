import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import PEPSProofs.AmplitudeFinitePowersFactor

/-! The outer degree of the formal log agrees with the total weight of its patches. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open MvPolynomial (IsWeightedHomogeneous)

variable {ι : Type*} {w : ι → ℕ} {P Q : PatchSeries ι}

/-- Powers of the auxiliary variable record total patch weight, with multiplicity. -/
def TracksWeight (w : ι → ℕ) (P : PatchSeries ι) : Prop :=
  ∀ n, IsWeightedHomogeneous w (coeff n P) n

theorem tracksWeight_one (w : ι → ℕ) : TracksWeight w 1 := by
  intro n
  rw [coeff_one]
  split
  · subst n
    exact MvPolynomial.isWeightedHomogeneous_one ℚ w
  · exact MvPolynomial.isWeightedHomogeneous_zero ℚ w n

theorem TracksWeight.mul (hP : TracksWeight w P) (hQ : TracksWeight w Q) :
    TracksWeight w (P * Q) := by
  intro n
  rw [coeff_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun ij hij ↦ ?_
  exact Finset.mem_antidiagonal.mp hij ▸ (hP ij.1).mul (hQ ij.2)

theorem TracksWeight.pow (hP : TracksWeight w P) (k : ℕ) : TracksWeight w (P ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact tracksWeight_one w
  | succ k ih => rw [pow_succ]; exact ih.mul hP

theorem TracksWeight.logOf (hP : TracksWeight w P) (h₀ : constantCoeff P = 1) :
    TracksWeight w (PowerSeries.logOf P) := by
  intro n
  have hs : HasSubst (P - 1) := HasSubst.of_constantCoeff_zero' (by simp [h₀])
  have hm : TracksWeight w (P - 1) := by
    intro i
    rw [map_sub]
    exact (hP i).sub (tracksWeight_one w i)
  rw [logOf_eq, coeff_subst' hs, finsum_eq_sum _ (coeff_subst_finite' hs _ n)]
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ ↦ ?_
  rw [smul_eq_mul, coeff_log]
  split
  · rw [zero_mul]
    exact MvPolynomial.isWeightedHomogeneous_zero ℚ w n
  · exact (hm.pow k n).C_mul _

theorem TracksWeight.retained (hP : TracksWeight w P) (h₀ : constantCoeff P = 1)
    {h : ℕ} {a : Σ _ : ℕ, ι →₀ ℕ} (ha : a ∈ retainedTerms P h) :
    Finsupp.weight w a.2 = a.1 := by
  exact hP.logOf h₀ a.1 (MvPolynomial.mem_support_iff.mp (Finset.mem_sigma.mp ha).2)

theorem hardCore_tracksWeight {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Λ : Finset V) (w : Finset V → ℕ) :
    TracksWeight w (hardCore G Λ w) := by
  intro n
  rw [Polynomial.coeff_coe, hardCore, Polynomial.finsetSum_coeff]
  refine IsWeightedHomogeneous.sum _ _ _ fun A _ ↦ ?_
  rw [Polynomial.coeff_monomial]
  split
  · rename_i he
    rw [← he, familyWeight_patches, familyVariables_patches]
    exact IsWeightedHomogeneous.prod _ _ _ fun U _ ↦ MvPolynomial.isWeightedHomogeneous_X ℚ w U
  · exact MvPolynomial.isWeightedHomogeneous_zero ℚ w n

end PEPSProofs.AmplitudeFinitePowers
