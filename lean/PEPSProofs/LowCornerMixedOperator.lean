import PEPSProofs.LowCornerMixedRadial
import PEPSProofs.CheckerboardSignedSpectralPrice

/-! The tilted joint state and its centered insertion before applying the
independent spectator measurements. -/

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar
  boundaryRotatedObservable boundaryFactor)

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  {D k : ℕ}

/-- The retained row factor in the mixed Wick pairing. -/
def mixedRow (k : ℕ) : ℝ := (1 - ((k : ℝ) ^ 2)⁻¹) / k

theorem mixedRow_nonneg [NeZero k] : 0 ≤ mixedRow k := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  exact div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hk)))
    (Nat.cast_nonneg _)

namespace MixedSpectrum

variable (s : MixedSpectrum I k)

def W (t : ℝ) (E : Matrix I I ℂ) := checkerboardWhitenedInput (s.c t) E

def N (t : ℝ) (E : Matrix I I ℂ) := mixedN (s.p t) (s.c t) E

def J (t : ℝ) (B : Matrix (I × R) (I × R) ℂ) :=
  (s.b t)⁻¹ • checkerboardWhitenedInput (fun x : I × R ↦ s.c t x.1) B

def K (t : ℝ) (E : Matrix I I ℂ) (B : Matrix (I × R) (I × R) ℂ) :=
  Matrix.tensorMapId (mulLeftLinearMap I ℂ (s.N t E) + mulRightLinearMap I ℂ (s.N t E))
    (s.J t B)

theorem K_eq (t : ℝ) (E : Matrix I I ℂ) (B : Matrix (I × R) (I × R) ℂ) :
    let H := s.N t E ⊗ₖ (1 : Matrix R R ℂ)
    s.K t E B = H * s.J t B + s.J t B * H := by
  intro H
  ext ⟨i,r⟩ ⟨j,u⟩
  rw [K, Matrix.tensorMapId_apply]
  let X := Matrix.bipartiteSlice (s.J t B) r u
  change (s.N t E * X + X * s.N t E) i j = _
  simp [X, H, Matrix.bipartiteSlice, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem J_marginal (B : Matrix (I × R) (I × R) ℂ)
    (hB : partialTraceRight B = diagonal (fun i ↦ (s.v i : ℂ))) {t : ℝ} (ht : 0 ≤ t) :
    partialTraceRight (s.J t B) = diagonal (fun i ↦ (s.p t i : ℂ)) := by
  have he : partialTraceRight (checkerboardWhitenedInput (fun x : I × R ↦ s.c t x.1) B) =
      s.W t (partialTraceRight B) := by
    ext i j
    simp only [W, checkerboardWhitenedInput, Matrix.partialTraceRight_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [J, Matrix.partialTraceRight_real_smul, he, hB]
  ext i j
  by_cases hij : i = j
  · subst j
    have hc : (Real.sqrt (s.c t i) : ℂ) * (Real.sqrt (s.c t i) : ℂ) = s.c t i := by
      exact_mod_cast Real.mul_self_sqrt (s.c_pos ht i).le
    simp only [W, checkerboardWhitenedInput, Matrix.smul_apply, Complex.real_smul,
      Matrix.mul_diagonal, Matrix.diagonal_apply_eq, p,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_right_comm _ (s.v i : ℂ), hc]
    ring
  simp [W, checkerboardWhitenedInput, hij]

theorem K_bound (E : Matrix I I ℂ) (B : Matrix (I × R) (I × R) ℂ)
    (hE : E.IsHermitian) (hB : B.PosSemidef)
    (hmarg : partialTraceRight B = diagonal (fun i ↦ (s.v i : ℂ))) {t : ℝ} (ht : 0 ≤ t) :
    frobeniusNormSq (s.K t E B) ≤ 4 / 3 * frobeniusNormSq E := by
  have hJ : (s.J t B).PosSemidef :=
    (checkerboardWhitenedInput_posSemidef _ B hB).smul (inv_nonneg.mpr (s.b_pos ht).le)
  rw [s.K_eq]
  exact mixedN_anticommutator_bound (s.p t) (s.c t) E (s.J t B)
    (s.p_nonneg ht) (s.p_total ht) (fun i ↦ (s.c_pos ht i).le) (s.c_le_one ht)
    hE hJ (s.J_marginal B hmarg ht)

theorem W_bound (E : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    frobeniusNormSq (s.W t E) ≤ frobeniusNormSq E := by
  simp only [W, checkerboardWhitenedInput, frobeniusNormSq, Matrix.frobenius_norm_sq_eq_sum,
    Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.sq_sqrt (s.c_pos ht i).le, Real.sq_sqrt (s.c_pos ht j).le]
  exact (mul_le_of_le_one_right (mul_nonneg (s.c_pos ht i).le (sq_nonneg _))
    (s.c_le_one ht j)).trans (mul_le_of_le_one_left (sq_nonneg _) (s.c_le_one ht i))

variable (es : List (Endpoint D))

theorem K_coefficient (E : Matrix I I ℂ)
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) (a : BoundaryDirection es) {t : ℝ} (ht : 0 ≤ t) :
    let X := s.W t (checkerboardSpectatorCoefficient es B U a)
    s.b t • checkerboardSpectatorCoefficient es (s.K t E B) U a = s.N t E * X + X * s.N t E := by
  intro X
  let Y := checkerboardSpectatorCoefficient es (s.J t B) U a
  have hK : checkerboardSpectatorCoefficient es (s.K t E B) U a = s.N t E * Y + Y * s.N t E :=
    FrontierFive.Cut.readRight_tensorMapId _ (s.J t B) (boundaryRotatedObservable es U a)
  have hY : s.b t • Y = X := by
    have he : Y = (s.b t)⁻¹ • X := by
      dsimp only [Y, X, W, J]
      rw [checkerboardSpectatorCoefficient_whitenedInput]
      ext i j
      change readRight _ (boundaryRotatedObservable es U a) i j = _
      rw [Matrix.smul_apply]
      change _ = _ • readRight _ (boundaryRotatedObservable es U a) i j
      simp only [readRight_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
    rw [he, smul_smul, mul_inv_cancel₀ (s.b_pos ht).ne', one_smul]
  rw [hK, smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, hY]

end MixedSpectrum

end PEPSProofs.LowCorner
