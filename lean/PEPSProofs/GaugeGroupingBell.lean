import QICLean.Channel.WeylTwirl
import QICLean.Algebra.UnitaryMulVecInner
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Bell coordinates for the two-wire factor of the three-wire separator. -/

open Matrix
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

noncomputable def fourierRoot (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

theorem fourierRoot_primitive : IsPrimitiveRoot (fourierRoot d) d :=
  Complex.isPrimitiveRoot_exp d (NeZero.ne d)

/-- Bell coordinates are obtained by grouping the diagonals of a two-wire
array by their cyclic displacement and taking a Fourier transform on each. -/
noncomputable def bellCoordinates (w : ZMod d × ZMod d → ℂ) (ab : ZMod d × ZMod d) : ℂ :=
  (Matrix.weylFourier (fourierRoot d) *ᵥ fun j ↦ w (j, j + ab.1)) ab.2

private theorem fourier_preserves_square_sum (w : ZMod d → ℂ) :
    (∑ b, ‖(Matrix.weylFourier (fourierRoot d) *ᵥ w) b‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := Matrix.norm_eq_of_mulVec_eq (Matrix.weylFourier_mem_unitaryGroup (fourierRoot_primitive (d := d)))
    (x := WithLp.toLp 2 w) (x' := WithLp.toLp 2 (Matrix.weylFourier (fourierRoot d) *ᵥ w)) rfl
  have h' := congrArg (fun x : ℝ ↦ x ^ 2) h
  change ‖(WithLp.toLp 2 (Matrix.weylFourier (fourierRoot d) *ᵥ w) : EuclideanSpace ℂ (ZMod d))‖ ^ 2 =
    ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (ZMod d))‖ ^ 2 at h'
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : ZMod d ↦ ℂ),
    PiLp.norm_sq_eq_of_L2 (fun _ : ZMod d ↦ ℂ)] at h'
  exact h'

theorem bellCoordinates_parseval (w : ZMod d × ZMod d → ℂ) :
    (∑ ab, ‖bellCoordinates w ab‖ ^ 2) = ∑ jk, ‖w jk‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [bellCoordinates, fourier_preserves_square_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Equiv.sum_comp (Equiv.addLeft j) (fun k ↦ ‖w (j, k)‖ ^ 2)

private theorem fourierEntry_norm (b j : ZMod d) :
    ‖Matrix.weylFourier (fourierRoot d) b j‖ = (Real.sqrt d)⁻¹ := by
  simp [Matrix.weylFourier, norm_pow,
    IsPrimitiveRoot.norm'_eq_one (fourierRoot_primitive (d := d)) (NeZero.ne d),
    Real.sqrt_nonneg, one_div]

theorem bellCoordinates_product_norm_le (y z : ZMod d → ℂ)
    (hy : (∑ j, ‖y j‖ ^ 2) = 1) (hz : (∑ j, ‖z j‖ ^ 2) = 1)
    (ab : ZMod d × ZMod d) :
    ‖bellCoordinates (fun jk ↦ y jk.1 * z jk.2) ab‖ ≤ (Real.sqrt d)⁻¹ := by
  have hz' : (∑ j, ‖z (j + ab.1)‖ ^ 2) = 1 := by
    exact (Equiv.sum_comp (Equiv.addRight ab.1) (fun j ↦ ‖z j‖ ^ 2)).trans hz
  have hprod : (∑ j, ‖y j‖ * ‖z (j + ab.1)‖) ≤ 1 := by
    simpa only [hy, hz', Real.sqrt_one, mul_one] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖y j‖) (fun j ↦ ‖z (j + ab.1)‖)
  unfold bellCoordinates
  rw [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, fourierEntry_norm, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hprod


/-- A product vector occupies at least `d` Bell coordinates. -/
theorem bellCoordinates_product_support (y z : ZMod d → ℂ)
    (hy : (∑ j, ‖y j‖ ^ 2) = 1) (hz : (∑ j, ‖z j‖ ^ 2) = 1) :
    d ≤ (Finset.univ.filter fun ab ↦ bellCoordinates (fun jk ↦ y jk.1 * z jk.2) ab ≠ 0).card := by
  classical
  let w : ZMod d × ZMod d → ℂ := fun jk ↦ y jk.1 * z jk.2
  let s := Finset.univ.filter fun ab ↦ bellCoordinates w ab ≠ 0
  have hParseval : (∑ ab, ‖bellCoordinates w ab‖ ^ 2) = 1 := by
    rw [bellCoordinates_parseval, Fintype.sum_prod_type]
    simp_rw [w, norm_mul, mul_pow, ← Finset.mul_sum, hz, mul_one]
    exact hy
  have hsubset : (∑ ab ∈ s, ‖bellCoordinates w ab‖ ^ 2) =
      ∑ ab, ‖bellCoordinates w ab‖ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro ab _ hab
    have hzero : bellCoordinates w ab = 0 := by simpa [s] using hab
    simp [hzero]
  have hpt (ab : ZMod d × ZMod d) : ‖bellCoordinates w ab‖ ^ 2 ≤ (d : ℝ)⁻¹ := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (bellCoordinates_product_norm_le y z hy hz ab) 2
    simpa only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)] using h
  have hsum := Finset.sum_le_sum (s := s) (fun ab _ ↦ hpt ab)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [hsubset, hParseval, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hsum
  change d ≤ s.card
  have hle : (d : ℝ) ≤ s.card := by simpa only [one_mul] using (le_div_iff₀ hd).mp hsum
  exact_mod_cast hle

/-- The Bell coordinate map is a complex linear change of basis. -/
noncomputable def bellLinear (d : ℕ) [NeZero d] :
    (ZMod d × ZMod d → ℂ) →ₗ[ℂ] (ZMod d × ZMod d → ℂ) where
  toFun := bellCoordinates
  map_add' y z := by
    funext ab
    exact congrFun (Matrix.mulVec_add (Matrix.weylFourier (fourierRoot d))
        (fun j ↦ y (j, j + ab.1)) (fun j ↦ z (j, j + ab.1))) ab.2
  map_smul' a y := by
    funext ab
    exact congrFun (Matrix.mulVec_smul (Matrix.weylFourier (fourierRoot d)) a
        (fun j ↦ y (j, j + ab.1))) ab.2

private theorem bellLinear_injective : Function.Injective (bellLinear d) := by
  apply (injective_iff_map_eq_zero (bellLinear d)).mpr
  intro w h
  have hw := bellCoordinates_parseval w
  change bellCoordinates w = 0 at h
  rw [h] at hw
  simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hw
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖w j‖)).mp hw.symm
  funext j
  simpa using he j (Finset.mem_univ _)

noncomputable def bellLinearEquiv (d : ℕ) [NeZero d] :
    (ZMod d × ZMod d → ℂ) ≃ₗ[ℂ] (ZMod d × ZMod d → ℂ) :=
  LinearEquiv.ofBijective (bellLinear d)
    ⟨bellLinear_injective, LinearMap.surjective_of_injective bellLinear_injective⟩

end PEPSProofs.GaugeGrouping
