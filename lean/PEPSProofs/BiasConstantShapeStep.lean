import PEPSProofs.BiasConstantCounts
import PEPSProofs.ReadoutDeletionEightShapeLeafTariff

/-! A local estimate for the shape factors of `bias:prop:partialsix`.
After dividing out the desired rate, inserting a site costs one factor
for its first contact and a different factor for each further contact. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

def scaledShape (S : Finset (TorusVertex L L)) : ℝ :=
  weight S / (0.99 : ℝ) ^ S.card

theorem scaledShape_nonneg (S : Finset (TorusVertex L L)) : 0 ≤ scaledShape S := by
  exact div_nonneg (shapeWeight_nonneg ..) (by positivity)

private theorem shapeY_sq_pow : (shapeY ^ 2) ^ 11 = ((5 : ℝ) ^ 3)⁻¹ := by
  rw [shapeY, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5),
    show (-3 / 22 : ℝ) * ↑(2 * 11 : ℕ) = -(↑(3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_natCast]

private theorem first_contact_le : shapeX * shapeY ^ 2 / 0.99 ≤ 0.20012 := by
  apply le_of_pow_le_pow_left₀ (n := 11) (by decide) (by norm_num)
  rw [div_pow, mul_pow, shapeY_sq_pow, shapeX, mul_pow,
    ← Real.rpow_mul_natCast (show 0 ≤ secondBase by unfold secondBase; norm_num),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1.368),
    show (3 / 11 : ℝ) * ↑(11 : ℕ) = ↑(3 : ℕ) by norm_num,
    show (8 / 11 : ℝ) * ↑(11 : ℕ) = ↑(8 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  norm_num [secondBase]

private theorem further_contact_le : (shapeY ^ 2)⁻¹ ≤ 1.5511 := by
  apply le_of_pow_le_pow_left₀ (n := 11) (by decide) (by norm_num)
  rw [inv_pow, shapeY_sq_pow]
  norm_num

variable [Fact (2 < L)]

private theorem boundary_singleton (v : TorusVertex L L) :
    supportBoundaryCount (torusGraph L L) {v} = 4 := by
  rw [supportBoundaryCount, Finset.sum_singleton, Finset.sdiff_eq_self_of_disjoint (by simp)]
  exact torus_degree_four v

theorem scaledShape_singleton_le_one (v : TorusVertex L L) : scaledShape {v} ≤ 1 := by
  have hy : shapeY ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hy₂ : shapeY ^ 2 ≤ 1 := pow_le_one₀ (by unfold shapeY; positivity) hy
  rw [scaledShape, weight, shapeWeight, Finset.card_singleton, boundary_singleton,
    pow_one, pow_one]
  calc
    _ = shapeX * shapeY ^ 2 / 0.99 * shapeY ^ 2 := by ring
    _ ≤ 0.20012 * 1 := mul_le_mul first_contact_le hy₂ (sq_nonneg _) (by norm_num)
    _ ≤ 1 := by norm_num

/-- A first contact adds two boundary edges. Each additional contact
cancels two of them, including edges across the seams of the torus. -/
theorem scaledShape_insert (S : Finset (TorusVertex L L)) (v : TorusVertex L L)
    (hv : v ∉ S) (hh : 1 ≤ ((torusGraph L L).neighborFinset v ∩ S).card) :
    scaledShape (insert v S) ≤ scaledShape S *
      (0.20012 * (1.5511 : ℝ) ^ (((torusGraph L L).neighborFinset v ∩ S).card - 1)) := by
  let k := ((torusGraph L L).neighborFinset v ∩ S).card - 1
  have hb := readoutEight_boundary_union_add_contacts (torusGraph L L) S {v}
    (Finset.disjoint_singleton_right.mpr hv)
  rw [Finset.union_singleton, Finset.sum_singleton, boundary_singleton] at hb
  have hy : 0 < shapeY := by unfold shapeY; positivity
  have hper : shapeY ^ supportBoundaryCount (torusGraph L L) (insert v S) =
      shapeY ^ supportBoundaryCount (torusGraph L L) S * shapeY ^ 2 * (shapeY ^ 2)⁻¹ ^ k := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  calc
    _ = scaledShape S * (shapeX * shapeY ^ 2 / 0.99 * (shapeY ^ 2)⁻¹ ^ k) := by
      unfold scaledShape weight shapeWeight
      rw [Finset.card_insert_of_notMem hv, hper, pow_succ shapeX, pow_succ (0.99 : ℝ)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul first_contact_le (pow_le_pow_left₀ (by positivity) further_contact_le k)
        (by positivity) (by norm_num)) (scaledShape_nonneg S)

end PEPSProofs.BiasConstant
