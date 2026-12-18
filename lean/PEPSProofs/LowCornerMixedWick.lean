import PEPSProofs.LowCornerMixedHaar

/-! The signed Wick coefficient and its exact radial correction, with the
spectators still explicit. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar boundaryFactor)

variable {I : Type*} [Fintype I] [DecidableEq I] {D k : ℕ}

namespace MixedSpectrum

variable (s : MixedSpectrum I k)

def perturbationDiag (E : Matrix I I ℂ) (i : I) := (E i i).re

/-- The original Wick insertion carries the scalar `t b m`. -/
def rawBlock (t : ℝ) (E B : Matrix I I ℂ) :=
  s.W t E * s.W t B + s.W t B * s.W t E -
    ((t * s.b t * s.m (perturbationDiag E) t : ℝ) : ℂ) • s.W t B

theorem W_trace [NeZero k] (E : Matrix I I ℂ) (hE : E.IsHermitian) (htr : E.trace = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (k : ℂ) * (s.W t E).trace = -((t * s.b t * s.m (perturbationDiag E) t : ℝ) : ℂ) := by
  let d := perturbationDiag E
  have hd : ∑ i, d i = 0 := by
    simpa only [d, perturbationDiag, Matrix.trace, Matrix.diag_apply, Complex.re_sum,
      Complex.zero_re] using congrArg Complex.re htr
  have he : (s.W t E).trace = ((∑ i, s.c t i * d i : ℝ) : ℂ) := by
    simp only [W, checkerboardWhitenedInput, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : (d i : ℂ) = E i i := Complex.conj_eq_iff_re.mp (hE.apply i i)
    have hc : (Real.sqrt (s.c t i) : ℂ) * (Real.sqrt (s.c t i) : ℂ) = s.c t i := by
      exact_mod_cast Real.mul_self_sqrt (s.c_pos ht i).le
    rw [mul_right_comm, hr, hc]
  rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, s.trace_center d hd ht,
    Complex.ofReal_neg]

theorem wick_block [NeZero k] (E A B : Matrix I I ℂ) (hE : E.IsHermitian) (htr : E.trace = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, cbSigned_cubic (s.W t E) (s.W t A) (s.W t B) g ∂law (Fin k × I)).re =
      mixedRow k * (s.W t A * s.rawBlock t E B).trace.re := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have he : (s.W t E).trace • s.W t B +
      ((k : ℂ)⁻¹) • (s.W t E * s.W t B + s.W t B * s.W t E) =
      ((k : ℂ)⁻¹) • s.rawBlock t E B := by
    have hh := s.W_trace E hE htr ht
    conv_rhs =>
      rw [rawBlock, sub_eq_add_neg, ← neg_smul, ← hh, smul_add, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ hk, one_mul, add_comm]
  have h := (checkerboard_signedWick_integrable_and_eq (k := k)
    (s.W t E) (s.W t A) (s.W t B)).2
  unfold cbSigned_cubic
  rw [h, he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  have hc : (1 - ((k : ℂ) ^ 2)⁻¹) * (k : ℂ)⁻¹ = (mixedRow k : ℂ) := by
    simp [mixedRow, div_eq_mul_inv]
  rw [hc, Complex.re_ofReal_mul]

theorem rawBlock_difference (E B : Matrix I I ℂ) (t : ℝ) (i j : I) :
    let d := perturbationDiag E
    let r := (1 + s.c t i + s.c t j) * s.m d t + s.q d t - t * s.b t * s.m d t
    (s.rawBlock t E B - (s.N t E * s.W t B + s.W t B * s.N t E)) j i =
      (r : ℂ) * s.W t B j i := by
  intro d r
  have he : s.N t E = s.W t E - (s.m d t : ℂ) • diagonal (fun i ↦ (s.c t i : ℂ)) -
      (((s.m d t + s.q d t) / 2 : ℝ) : ℂ) • 1 := rfl
  simp only [rawBlock, he, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, r, d,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem W_pair (A B : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    s.W t A i j * s.W t B j i = ((s.c t i * s.c t j : ℝ) : ℂ) * (A i j * B j i) := by
  have hc (l : I) : (Real.sqrt (s.c t l) : ℂ) * (Real.sqrt (s.c t l) : ℂ) = s.c t l := by
    exact_mod_cast Real.mul_self_sqrt (s.c_pos ht l).le
  simp only [W, checkerboardWhitenedInput, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Complex.ofReal_mul]
  conv_rhs => rw [← hc i, ← hc j]
  ring

theorem rawBlock_trace (E A B : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (s.W t A * s.rawBlock t E B).trace.re =
      (s.W t A * (s.N t E * s.W t B + s.W t B * s.N t E)).trace.re +
        ∑ i, ∑ j, s.correction (perturbationDiag E) t i j * (A i j * B j i).re := by
  rw [← sub_eq_iff_eq_add', ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [s.rawBlock_difference E B t i j, mul_left_comm, s.W_pair A B ht i j,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  unfold correction
  ring

variable (es : List (Endpoint D))

def wickTerm [NeZero k] (t : ℝ) (E : Matrix I I ℂ) (A B : Joint es I) (U : BoundarySample es) :=
  ∑ a, (∫ g, cbSigned_cubic (s.W t E)
    (s.W t (checkerboardSpectatorCoefficient es A U a))
    (s.W t (checkerboardSpectatorCoefficient es B U a)) g ∂law (Fin k × I)).re

/-- A fixed array of spectator pairings, independent of the radial variable. -/
def blockCharge (k : ℕ) (A B : Joint es I) (i j : I) (U : BoundarySample es) :=
  mixedRow k * ∑ a, (checkerboardSpectatorCoefficient es A U a i j *
    checkerboardSpectatorCoefficient es B U a j i).re

omit [Fintype I] [DecidableEq I] in
theorem blockCharge_integrable (A B : Joint es I) (i j : I) :
    Integrable (blockCharge es k A B i j) (boundaryHaar es) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  refine continuous_const.mul (continuous_finsetSum _ fun a _ ↦ ?_)
  have h₁ := (continuous_apply j).comp ((continuous_apply i).comp (coefficient_continuous es A a))
  have h₂ := (continuous_apply i).comp ((continuous_apply j).comp (coefficient_continuous es B a))
  exact Complex.continuous_re.comp (h₁.mul h₂)

theorem wickTerm_eq [NeZero k] (E : Matrix I I ℂ) (A B : Joint es I) (U : BoundarySample es)
    (hE : E.IsHermitian) (htr : E.trace = 0) {t : ℝ} (ht : 0 ≤ t) :
    s.wickTerm es t E A B U =
      s.b t * (mixedRow k * s.pairing es t A (s.K t E B) U) +
        ∑ i, ∑ j, s.correction (perturbationDiag E) t i j * blockCharge es k A B i j U := by
  let X := checkerboardSpectatorCoefficient es A U
  let Y := checkerboardSpectatorCoefficient es B U
  let Z := checkerboardSpectatorCoefficient es (s.K t E B) U
  let C := s.correction (perturbationDiag E) t
  have hmain (a : BoundaryDirection es) :
      (s.W t (X a) * (s.N t E * s.W t (Y a) + s.W t (Y a) * s.N t E)).trace.re =
        s.b t * (s.W t (X a) * Z a).trace.re := by
    rw [← s.K_coefficient es E B U a ht, Matrix.mul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul]
  have hsum : (∑ a, ∑ i, ∑ j, C i j * (X a i j * Y a j i).re) =
      ∑ i, ∑ j, C i j * ∑ a, (X a i j * Y a j i).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  unfold wickTerm
  simp_rw [s.wick_block E _ _ hE htr ht, s.rawBlock_trace E _ _ ht]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, mul_add]
  congr 1
  · change mixedRow k * (∑ a, (s.W t (X a) *
        (s.N t E * s.W t (Y a) + s.W t (Y a) * s.N t E)).trace.re) = _
    simp_rw [hmain, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

def meanCharge (k : ℕ) (A B : Joint es I) (i j : I) :=
  ∫ U, blockCharge es k A B i j U ∂boundaryHaar es

theorem wickTerm_integral [NeZero k] (E : Matrix I I ℂ) (A B : Joint es I)
    (hE : E.IsHermitian) (htr : E.trace = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (s.wickTerm es t E A B) (boundaryHaar es) ∧
      (∫ U, s.wickTerm es t E A B U ∂boundaryHaar es) =
        s.b t * (mixedRow k * ∫ U, s.pairing es t A (s.K t E B) U ∂boundaryHaar es) +
          ∑ i, ∑ j, s.correction (perturbationDiag E) t i j * meanCharge es k A B i j := by
  let C := s.correction (perturbationDiag E) t
  have h₁ := ((s.pairing_integrable es t A (s.K t E B)).const_mul (mixedRow k)).const_mul (s.b t)
  have h₂ (i j : I) : Integrable (fun U ↦ C i j * blockCharge es k A B i j U) (boundaryHaar es) :=
    (blockCharge_integrable (k := k) es A B i j).const_mul _
  have h₃ (i : I) := integrable_finsetSum Finset.univ (fun j _ ↦ h₂ i j)
  have h₄ := integrable_finsetSum Finset.univ (fun i _ ↦ h₃ i)
  have he : s.wickTerm es t E A B = fun U ↦
      s.b t * (mixedRow k * s.pairing es t A (s.K t E B) U) +
        ∑ i, ∑ j, C i j * blockCharge es k A B i j U :=
    funext fun U ↦ s.wickTerm_eq es E A B U hE htr ht
  rw [he]
  refine ⟨h₁.add h₄, ?_⟩
  rw [integral_add h₁ h₄, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ h₃ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ h₂ i j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

theorem wickTerm_bound [NeZero k] (E : Matrix I I ℂ) (A B : Joint es I)
    (hE : E.IsHermitian) (htr : E.trace = 0) (hB : B.PosSemidef)
    (hmarg : partialTraceRight B = diagonal (fun i ↦ (s.v i : ℂ))) {t : ℝ} (ht : 0 ≤ t) :
    |t ^ 2 * (s.Z t * ∫ U, s.wickTerm es t E A B U ∂boundaryHaar es) -
        s.defect (perturbationDiag E) (meanCharge es k A B) t| ≤
      cbSigned_price es k E A * (7 / 6) * (t ^ 2 * (s.Z t * s.b t)) := by
  rw [(s.wickTerm_integral es E A B hE htr ht).2, defect]
  have h := s.K_pairing_bound es E A B hE hB hmarg ht
  have hn : 0 ≤ t ^ 2 * (s.Z t * s.b t) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (s.Z_nonneg ht) (s.b_pos ht).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hn)
  rw [← abs_of_nonneg hn, ← abs_mul]
  apply le_of_eq
  congr 1
  ring

end MixedSpectrum

end PEPSProofs.LowCorner
