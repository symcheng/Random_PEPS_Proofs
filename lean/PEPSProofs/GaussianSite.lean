import QICLean.Probability.ComplexGaussian.Covariance

/-!
# The one-site covariance in `lem:support`

QICLean supplies the law of standard circular complex Gaussians and the
covariance of an average of independent centered products. Here its sample index
is a pair of a physical row and a virtual multi-index. The finite-graph
contraction and edge-loop count are separate steps of the paper's proof.
-/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry of the normalized double tensor `Mₓ = (1/p) ∑ₛ |aₛ⟩⟨aₛ|`. -/
noncomputable def gaussianSiteEntry (p : ℕ) (i j : ι) (x : Sample (Fin p × ι)) : ℂ :=
  (p : ℂ)⁻¹ * ∑ s : Fin p, coordinate (s, i) x * conj (coordinate (s, j) x)

/-- The paper's centered tensor entry is the centered sample mean in QICLean. -/
theorem gaussianSiteEntry_sub_delta {p : ℕ} (hp : 0 < p)
    (i j : ι) (x : Sample (Fin p × ι)) :
    gaussianSiteEntry p i j x - delta i j = sampleAverage p i j x := by
  have hdiag (s : Fin p) : delta (s, i) (s, j) = delta i j := by simp [delta]
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hp)
  simp only [gaussianSiteEntry, sampleAverage, centered, hdiag, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- `E[Mₓ - I] = 0` entrywise, for every positive physical dimension. -/
theorem gaussianSite_centered_mean {p : ℕ} (hp : 0 < p) (i j : ι) :
    (∫ x, (gaussianSiteEntry p i j x - delta i j) ∂law (Fin p × ι)) = 0 := by
  simp_rw [gaussianSiteEntry_sub_delta hp]
  exact integral_sampleAverage p i j

/-- The centered covariance used in the proof of `lem:support`, including
coincident virtual indices and the rank-one case `p = 1`. -/
theorem gaussianSite_centered_covariance {p : ℕ} (hp : 0 < p) (i j k l : ι) :
    (∫ x, (gaussianSiteEntry p i j x - delta i j) *
      conj (gaussianSiteEntry p k l x - delta k l) ∂law (Fin p × ι)) =
      (p : ℂ)⁻¹ * (delta i k * delta j l) := by
  simp_rw [gaussianSiteEntry_sub_delta hp]
  exact integral_sampleAverage_mul_conj p hp i j k l

end PEPSProofs
