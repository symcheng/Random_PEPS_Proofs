import PEPSProofs.ReadoutWishartMoment
import PEPSProofs.ReadoutWishartGram
import PEPSProofs.ReadoutSeedGaussianOutput

/-! The fully traced three-site path with pure exterior vectors. Both
endpoint Wishart Grams contribute the spectral floor of the central output. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem seedKronecker_floor {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) {a b : ℝ} (ha : 0 ≤ a) (hY : Y.PosSemidef)
    (hX_floor : (X - (a : ℂ) • 1).PosSemidef) (hY_floor : (Y - (b : ℂ) • 1).PosSemidef) :
    ((X ⊗ₖ Y) - ((a * b : ℝ) : ℂ) • 1).PosSemidef := by
  let A : Matrix I I ℂ := (a : ℂ) • 1
  let B : Matrix J J ℂ := (b : ℂ) • 1
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul (by exact_mod_cast ha)
  have h_id : A ⊗ₖ B = ((a * b : ℝ) : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) := by
    simp only [A, B, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      Matrix.one_kronecker_one, Complex.ofReal_mul]
    rw [mul_comm]
  have h_eq : (X ⊗ₖ Y) - (A ⊗ₖ B) = ((X - A) ⊗ₖ Y) + (A ⊗ₖ (Y - B)) := by
    have h_X : X ⊗ₖ Y = ((X - A) ⊗ₖ Y) + (A ⊗ₖ Y) := by
      rw [← Matrix.add_kronecker, sub_add_cancel]
    have h_Y : A ⊗ₖ Y = (A ⊗ₖ (Y - B)) + (A ⊗ₖ B) := by
      rw [← Matrix.kronecker_add, sub_add_cancel]
    rw [h_X, h_Y]
    abel
  rw [← h_id, h_eq]
  exact (hX_floor.kronecker hY).add (hA.kronecker hY_floor)

abbrev SeedEndpoint (d : ℕ) := Sample (Fin d) × Sample (Fin d)
abbrev SeedMiddle (d : ℕ) := Sample (Fin 2 × (Fin d × Fin d))

def purePathSeedMap {d : ℕ} (x y : SeedEndpoint d) : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin d × Fin d)) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (seedWishartRows x.1 x.2 ⊗ₖ seedWishartRows y.1 y.2)

/-- The squared norm of the two central slices after contraction with both
endpoint row matrices. Only deterministic scaling separates this raw
Gaussian form from the normalized tensor contraction. -/
def purePathSeedNormSq {d : ℕ} (x y : SeedEndpoint d) (z : SeedMiddle d) : ℝ :=
  ‖(purePathSeedMap x y).toEuclideanLin (sampleEquiv z)‖ ^ 2

theorem purePathSeedMap_gram_floor {d : ℕ} (x y : SeedEndpoint d)
    (hx : 0 < seedWishartDet x.1 x.2) (hy : 0 < seedWishartDet y.1 y.2) :
    let M := purePathSeedMap x y
    let m : ℝ := (seedWishartInvTrace x.1 x.2)⁻¹ * (seedWishartInvTrace y.1 y.2)⁻¹
    (M * Mᴴ - (m : ℂ) • 1).PosSemidef := by
  intro M m
  let X := seedWishartGram x.1 x.2
  let Y := seedWishartGram y.1 y.2
  let a := (seedWishartInvTrace x.1 x.2)⁻¹
  let b := (seedWishartInvTrace y.1 y.2)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr (seedWishartInvTrace_pos x.1 x.2 hx)).le
  have h_X := seedWishartGram_spectral_floor x.1 x.2 hx
  have h_Y := seedWishartGram_spectral_floor y.1 y.2 hy
  have h_XY : (X ⊗ₖ Y - (m : ℂ) • 1).PosSemidef :=
    seedKronecker_floor X Y ha (seedWishartGram_posSemidef y.1 y.2) h_X h_Y
  have h_final := seedKronecker_floor (1 : Matrix (Fin 2) (Fin 2) ℂ) (X ⊗ₖ Y) (a := 1) (b := m)
    zero_le_one ((seedWishartGram_posSemidef x.1 x.2).kronecker (seedWishartGram_posSemidef y.1 y.2))
    (by simpa only [Complex.ofReal_one, one_smul, sub_self] using
      (show (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef from Matrix.PosSemidef.zero)) h_XY
  have hM : M * Mᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (X ⊗ₖ Y) := by
    unfold M purePathSeedMap X Y seedWishartGram
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul]
  rw [hM]
  simpa only [one_mul] using h_final

theorem purePathSeedNormSq_measurable (d : ℕ) :
    Measurable (fun w : (SeedEndpoint d × SeedEndpoint d) × SeedMiddle d ↦ purePathSeedNormSq w.1.1 w.1.2 w.2) := by
  have h_l (r : Fin 2) (i : Fin d) :
      Continuous (fun w : (SeedEndpoint d × SeedEndpoint d) × SeedMiddle d ↦ seedWishartRows w.1.1.1 w.1.1.2 r i) := by
    by_cases hr : r = 0
    · simp only [seedWishartRows, Matrix.of_apply, hr, ite_true]
      fun_prop
    · simp only [seedWishartRows, Matrix.of_apply, hr, ite_false]
      fun_prop
  have h_r (r : Fin 2) (i : Fin d) :
      Continuous (fun w : (SeedEndpoint d × SeedEndpoint d) × SeedMiddle d ↦ seedWishartRows w.1.2.1 w.1.2.2 r i) := by
    by_cases hr : r = 0
    · simp only [seedWishartRows, Matrix.of_apply, hr, ite_true]
      fun_prop
    · simp only [seedWishartRows, Matrix.of_apply, hr, ite_false]
      fun_prop
  have h_g (i : Fin 2 × (Fin d × Fin d)) :
      Continuous (fun w : (SeedEndpoint d × SeedEndpoint d) × SeedMiddle d ↦ sampleEquiv w.2 i) := by fun_prop
  unfold purePathSeedNormSq
  simp only [EuclideanSpace.norm_sq_eq]
  refine (continuous_finsetSum _ fun i _ ↦ ?_).measurable
  rcases i with ⟨s, i, j⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, purePathSeedMap]
  apply Continuous.pow
  apply Continuous.norm
  refine continuous_finsetSum _ fun k _ ↦ ?_
  rcases k with ⟨t, k, l⟩
  simp only [Matrix.kronecker_apply]
  exact (continuous_const.mul ((h_l i k).mul (h_r j l))).mul (h_g (t, k, l))

end PEPSProofs.ReadoutBorn
