import PEPSProofs.ReadoutGamma
import PEPSProofs.GraphGaussian
import PEPSProofs.ReadoutRate

/-! A fresh Gaussian insertion with an arbitrary trace-one cavity has the
inverse-fourth bound of a single Gaussian column, after diagonalizing only
the cavity. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem gaussianProbeTrace_inverse_fourth {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : 4 < p) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (h_trace : τ.trace = 1) :
    Integrable (fun x ↦ (gaussianProbeTrace (p := p) τ x ^ 4)⁻¹) (law (Fin p × I)) ∧
      (∫ x, (gaussianProbeTrace (p := p) τ x ^ 4)⁻¹ ∂law (Fin p × I)) ≤ inverseFourth p := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let w := hτ.isHermitian.eigenvalues
  let μ := law (Fin p × I)
  let R := gaussianRotateRows p U
  have hD : (U : Matrix I I ℂ)ᴴ * τ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hsum : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [h_trace, Complex.re_sum, w] using h.symm
  let Y (i : I) (x : Sample (Fin p × I)) := gaussianArrayColumns (R x) i
  have hY (i : I) : MeasurePreserving (Y i) μ (law (Fin p)) := by
    have he : MeasurePreserving (fun x : I → Sample (Fin p) ↦ x i) (gaussianColumnsLaw I p) (law (Fin p)) :=
      measurePreserving_eval _ i
    exact he.comp ((gaussianArrayColumns_measurePreserving p).comp (gaussianRotateRows_measurePreserving p U))
  have h_eq (x : Sample (Fin p × I)) : gaussianProbeTrace τ x = ∑ i, w i * gaussianColumnMean (Y i x) := by
    rw [← gaussianProbeTrace_conjugate U τ x, hD, gaussianProbeTrace_diagonal]
    rfl
  have hMoment := gaussianColumn_mixture_inverse_fourth μ w hp Y hτ.eigenvalues_nonneg hsum hY
  rw [inverseFourth_eq _ (by exact_mod_cast hp)]
  simpa only [h_eq] using hMoment

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- For each fixed exterior with nonzero weight, the actual insertion ratio
has the inverse fourth moment bound whenever at least five Gaussian rows
are present. -/
theorem gaussianGraph_fresh_cavity_inverse_fourth [NeZero p] (hp : 4 < p) (hD : D ≠ 0)
    (U : Finset V) (v : V) (hv : v ∉ U) (r : gaussianGraphOutsideSamples G D p v)
    (hr : partialContraction (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))) U ≠ 0) :
    let ratio (a : gaussianGraphSiteSample G D p v) :=
      let A := gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))
      partialContraction A (insert v U) / partialContraction A U
    Integrable (fun a ↦ (ratio a ^ 4)⁻¹) (gaussianGraphSiteLaw G D p v) ∧
      (∫ a, (ratio a ^ 4)⁻¹ ∂gaussianGraphSiteLaw G D p v) ≤ inverseFourth p := by
  intro ratio
  let A := gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))
  let τ := gaussianGraphCavityState A U v
  have h_ratio (a : gaussianGraphSiteSample G D p v) : ratio a = gaussianProbeTrace τ a :=
    gaussianGraph_readout_split_fresh U v hv hD r a
  simp_rw [h_ratio]
  exact gaussianProbeTrace_inverse_fourth hp τ (gaussianGraphCavityState_posSemidef A U v)
    (gaussianGraphCavityState_trace_one A U v hv hr)

end PEPSProofs.ReadoutBorn
