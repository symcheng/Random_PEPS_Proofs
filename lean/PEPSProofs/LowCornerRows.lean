import PEPSProofs.LowCornerRowsSpec
import PEPSProofs.LowCornerProbe
import PEPSProofs.LowCornerProjection
import PEPSProofs.CheckerboardCurveGaussian

/-! The normalized matrix and scalar squares of low-corner deletion.
Rotate the rows once to diagonalize the normalizer and transport each
probe on that same draw. Only the inverse moment uses the purity chord. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierTracelessBasis

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

private theorem row_spectral_data (hk : 6 ≤ k) (σ : Matrix I I ℂ)
    (hs : σ.PosSemidef) (ht : σ.trace = 1) :
    ∃ (U : unitaryGroup I ℂ) (u : I → ℝ), (∀ i, 0 ≤ u i) ∧
      (∑ q : Fin k × I, u q.2) = 1 ∧ (∑ q : Fin k × I, u q.2 ^ 2) = ‖σ‖ ^ 2 / k ∧
      ‖σ‖ ^ 2 / k ≤ (k : ℝ)⁻¹ ∧
      ∀ g, cbCurveRead σ g = checkerboardGaussianRayReadout (fun q : Fin k × I ↦ u q.2)
        (gaussianRotateRows k U g) := by
  obtain ⟨U, hU⟩ := cbCurve_eigenbasis hs
  have hsum : (∑ i, hs.isHermitian.eigenvalues i) = 1 := by
    have h := congrArg Complex.re hs.isHermitian.trace_eq_sum_eigenvalues
    simpa [ht, Complex.re_sum] using h.symm
  have hsquare : (∑ i, hs.isHermitian.eigenvalues i ^ 2) = ‖σ‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hs.isHermitian.eq,
      ← pow_two, hs.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨_, h₁, h₂⟩ := cbCurve_repeat (by omega : 3 ≤ k) hs.eigenvalues_nonneg hsum hsquare
  refine ⟨U, (fun i ↦ hs.isHermitian.eigenvalues i / k),
    (fun i ↦ div_nonneg (hs.eigenvalues_nonneg i) (Nat.cast_nonneg _)), h₁, h₂, ?_, ?_⟩
  · rw [← one_div]
    exact div_le_div_of_nonneg_right (FrontierHaar.frobenius_sq_le_one_of_density σ hs ht)
      (Nat.cast_nonneg _)
  intro g
  refine Eq.trans ?_ (cbCurve_read_diagonal hs.isHermitian.eigenvalues (gaussianRotateRows k U g))
  rw [← hU, cbCurveRead, cbCurveRead, cbWardConjugate, checkerboardSignedRowOutput_rotate]

private theorem row_rotated_integral (U : unitaryGroup I ℂ) {f : Sample (Fin k × I) → ℝ}
    (hf : Integrable f (law (Fin k × I))) :
    Integrable (fun g ↦ f (gaussianRotateRows k U g)) (law (Fin k × I)) ∧
    (∫ g, f (gaussianRotateRows k U g) ∂law (Fin k × I)) =
      ∫ g, f g ∂law (Fin k × I) := by
  have h := gaussianRotateRows_measurePreserving k U
  refine ⟨h.integrable_comp_of_integrable hf, ?_⟩
  have hm : AEStronglyMeasurable f (Measure.map (gaussianRotateRows k U) (law (Fin k × I))) := by
    rw [h.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map h.aemeasurable hm, h.map_eq]

private theorem row_inverse (hk : 6 ≤ k) (σ : Matrix I I ℂ) (u : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hsum : (∑ q : Fin k × I, u q.2) = 1)
    (hsq : (∑ q : Fin k × I, u q.2 ^ 2) = ‖σ‖ ^ 2 / k)
    (hp : ‖σ‖ ^ 2 / k ≤ (k : ℝ)⁻¹) :
    let Y := checkerboardGaussianRayReadout (fun q : Fin k × I ↦ u q.2)
    Integrable (fun g ↦ (Y g ^ 2)⁻¹) (law (Fin k × I)) ∧
    (∫ g, (Y g ^ 2)⁻¹ ∂law (Fin k × I)) ≤
      1 / ((1 - ‖σ‖ ^ 2 / k) * (1 - 2 * (‖σ‖ ^ 2 / k))) := by
  have hsmall : ‖σ‖ ^ 2 / k < 1 / 2 := hp.trans_lt (by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 2 < k)))
  exact (cbWard_inverse_second (fun q : Fin k × I ↦ u q.2)
    (fun q ↦ hu q.2) hsum hsq hsmall).2

theorem inverse_bound (hk : 6 ≤ k) (σ : Matrix I I ℂ) (hs : σ.PosSemidef) (ht : σ.trace = 1) :
    (∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)) ≤ 1 + (excess k : ℝ) * ‖σ‖ ^ 2 := by
  obtain ⟨U, u, hu, hsum, hsq, hp, hz⟩ := row_spectral_data hk σ hs ht
  obtain ⟨hi, h⟩ := row_inverse hk σ u hu hsum hsq hp
  simp_rw [hz]
  rw [(row_rotated_integral U hi).2]
  exact h.trans (inverse_chord hk (sq_nonneg _) (FrontierHaar.frobenius_sq_le_one_of_density σ hs ht))

/-- A single test observable. For a traceless row probe we pay only its
Frobenius size. For an identity row probe the input must be traceless. -/
private theorem row_test (hk : 6 ≤ k) (σ : Matrix I I ℂ) (hs : σ.PosSemidef) (ht : σ.trace = 1)
    (keep : Bool) (H : Matrix (Fin k) (Fin k) ℂ) (B : Matrix I I ℂ)
    (hb : if keep then H.trace = 0 else B.trace = 0) :
    Integrable (fun g ↦ ‖(deletionRowOutput B g * H).trace‖ ^ 2 / cbCurveRead σ g ^ 2)
      (law (Fin k × I)) ∧
    (∫ g, ‖(deletionRowOutput B g * H).trace‖ ^ 2 / cbCurveRead σ g ^ 2 ∂law (Fin k × I)) ≤
      (if keep then 1 else 1 + 2 / (k : ℝ)) * (‖H‖ ^ 2 * ‖B‖ ^ 2 / (k : ℝ) ^ 2) *
        ∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I) := by
  obtain ⟨U, u, hu, hsum, hsq, hp, hz⟩ := row_spectral_data hk σ hs ht
  let X := cbWardConjugate U B
  have hb' : if keep then H.trace = 0 else X.trace = 0 := by
    simpa only [X, cbWard_conjugate_trace] using hb
  obtain ⟨hi, h⟩ := probe_gram hk u hu hsum hsq hp keep (rowPair H X)
    (row_balanced keep H X hb')
  have he (g : Sample (Fin k × I)) :
      cbWardSignal (rowPair H X) (gaussianRotateRows k U g) =
        ‖(deletionRowOutput B g * H).trace‖ ^ 2 := by
    rw [cbWardSignal, rowPair, deletionRowOutput_pairing, Complex.normSq_eq_norm_sq]
    simp only [X, cbWardConjugate, checkerboardSignedRowOutput_rotate]
  obtain ⟨hri, hre⟩ := row_rotated_integral U hi
  have hme := (row_rotated_integral U (row_inverse hk σ u hu hsum hsq hp).1).2
  simp_rw [he, ← hz, ← div_eq_mul_inv] at hri hre
  simp_rw [← hz] at hme
  rw [row_size, show ‖X‖ ^ 2 = ‖B‖ ^ 2 from cbWard_conjugate_norm U B, ← hme] at h
  exact ⟨hri, hre.trans_le h⟩

theorem scalar_bound (hk : 6 ≤ k) (σ : Matrix I I ℂ) (hs : σ.PosSemidef) (ht : σ.trace = 1)
    (E : Matrix I I ℂ) (he : E.IsHermitian) (htr : E.trace = 0) :
    Integrable (fun g ↦ cbCurveRead E g ^ 2 / cbCurveRead σ g ^ 2) (law (Fin k × I)) ∧
    (∫ g, cbCurveRead E g ^ 2 / cbCurveRead σ g ^ 2 ∂law (Fin k × I)) ≤
      (1 + 2 / (k : ℝ)) / k * (∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)) * ‖E‖ ^ 2 := by
  have h := row_test hk σ hs ht false 1 E htr
  have hsignal (g : Sample (Fin k × I)) :
      ‖(deletionRowOutput E g * 1).trace‖ ^ 2 = cbCurveRead E g ^ 2 := by
    rw [Matrix.mul_one, output_real he g, Complex.norm_real, Real.norm_eq_abs, sq_abs, cbCurveRead]
  have hone : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ^ 2 = (k : ℝ) := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
    simp
  simp only [hsignal, hone, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]

variable [NeZero k]

theorem matrix_bound (hk : 6 ≤ k) (σ : Matrix I I ℂ) (hs : σ.PosSemidef) (ht : σ.trace = 1)
    (B : Matrix I I ℂ) :
    Integrable (fun g ↦ ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / cbCurveRead σ g ^ 2)
      (law (Fin k × I)) ∧
    (∫ g, ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / cbCurveRead σ g ^ 2 ∂law (Fin k × I)) ≤
      (1 - 1 / (k : ℝ) ^ 2) * (∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)) * ‖B‖ ^ 2 := by
  let f (a : Direction k) (g : Sample (Fin k × I)) :=
    ‖(deletionRowOutput B g * observable a).trace‖ ^ 2 / cbCurveRead σ g ^ 2
  let m := ∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)
  have h (a : Direction k) :
      Integrable (f a) (law (Fin k × I)) ∧
      (∫ g, f a g ∂law (Fin k × I)) ≤ ‖B‖ ^ 2 / (k : ℝ) ^ 2 * m := by
    have hn : ‖observable a‖ ^ 2 = 1 := by
      rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
        (observable_hermitian a).eq, observable_pair_trace, ite_eq_left rfl, Complex.one_re]
    simpa only [hn, ↓reduceIte, one_mul] using
      row_test hk σ hs ht true (observable a) B (observable_trace a)
  have he (g : Sample (Fin k × I)) :
      ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / cbCurveRead σ g ^ 2 = ∑ a, f a g := by
    rw [← projected_parseval, Finset.sum_div]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun a _ ↦ (h a).1), ?_⟩
  rw [integral_finsetSum _ (fun a _ ↦ (h a).1)]
  refine (Finset.sum_le_sum (fun a _ ↦ (h a).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_direction, nsmul_eq_mul,
    Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ k) (n := 2)), Nat.cast_pow, Nat.cast_one]
  change _ = (1 - 1 / (k : ℝ) ^ 2) * m * ‖B‖ ^ 2
  field_simp

theorem row_bounds (hk : 6 ≤ k) (σ : Matrix I I ℂ) (hs : σ.PosSemidef) (ht : σ.trace = 1) :
    RowBounds k σ := by
  exact ⟨inverse_bound hk σ hs ht, matrix_bound hk σ hs ht, scalar_bound hk σ hs ht⟩

end PEPSProofs.LowCorner
