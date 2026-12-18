import PEPSProofs.BiasConstantTurnLift

/-! Transfer of the weighted planar count in `fd:eq:seven-turn-count`
to the periodic supports in `bias:eq:contourcriterion`. -/

open PEPSProofs.ReadoutBorn
open ManyBody (SquareLatticeVertex squareLatticeGraph)
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

def boxTurnWeight {w h : ℕ} (B : Finset (SquareLatticeVertex w h)) : ℝ :=
  (0.47 : ℝ) ^ supportBoundaryCount (squareLatticeGraph w h) B *
    (5 / 8 : ℝ) ^ (2 * boxExcess B)

/-- The planar input has no loss for seams and no reference to torus periods. -/
def PlanarTurnEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
    (∑ B : ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n, boxTurnWeight B.val) ≤
      A * contourPrefactor n * (1.05 : ℝ) ^ n

private theorem lift_discount {L a b n : ℕ} [NeZero L] {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) (h : a * L ≤ b * L + 4 * n) :
    z ^ b ≤ ((z⁻¹ ^ (4 : ℕ)) ^ ((L : ℝ)⁻¹)) ^ n * z ^ a := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have ht : (a : ℝ) ≤ b + 4 * n / L := by
    have hh : (a : ℝ) * L ≤ b * L + 4 * (n : ℝ) := by exact_mod_cast h
    rw [← sub_le_iff_le_add', le_div_iff₀ hl]
    linarith only [hh]
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ 4,
    ← Real.rpow_mul (by positivity), Real.inv_rpow hz.le, ← Real.rpow_neg hz.le,
    ← Real.rpow_natCast z a, ← Real.rpow_add hz, ← Real.rpow_natCast z b]
  apply Real.rpow_le_rpow_of_exponent_ge hz hz'
  push_cast
  rw [div_eq_mul_inv] at ht
  linarith only [ht]

def turnSeam : ℝ := (0.47 : ℝ)⁻¹ ^ (4 : ℕ) * (((5 / 8 : ℝ) ^ (2 : ℕ))⁻¹ ^ (4 : ℕ))

private theorem lifted_weight {L n b k b' k' : ℕ} [NeZero L]
    (hb : b' * L ≤ b * L + 4 * n) (hk : k' * L ≤ k * L + 4 * n) :
    turnWeight n b k ≤
      ((1.05 : ℝ)⁻¹ ^ n * (turnSeam ^ ((L : ℝ)⁻¹)) ^ n) *
        ((0.47 : ℝ) ^ b' * (5 / 8 : ℝ) ^ (2 * k')) := by
  have h1 := lift_discount (z := 0.47) (by norm_num) (by norm_num) hb
  have h2 := lift_discount (z := (5 / 8 : ℝ) ^ 2) (by norm_num) (by norm_num) hk
  rw [turnWeight, pow_mul, pow_mul, mul_assoc, turnSeam, Real.mul_rpow (by positivity)
    (by positivity), mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ (1.05 : ℝ)⁻¹ ^ n)).trans_eq ?_
  ring

/-- The cut costs at most z^(-4n/L) y^(-8n/L), with a single
encoding used for both the perimeter and excess. -/
theorem turnCount_of_planar (h : PlanarTurnEstimate) : TurnCount := by
  obtain ⟨A, ha, hh⟩ := h
  have hs : 1 ≤ turnSeam := by norm_num [turnSeam]
  refine ⟨A, turnSeam, ha, hs, ?_⟩
  intro L _ _ _ _ v n
  obtain ⟨encode, hi, he⟩ := exists_turn_lift v n
  let T := ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n
  let W := fun B : T ↦ boxTurnWeight B.val
  let R := (1.05 : ℝ)⁻¹ ^ n * (turnSeam ^ ((L : ℝ)⁻¹)) ^ n
  have hr : 0 ≤ R := by have : 0 < turnSeam := zero_lt_one.trans_le hs; unfold R; positivity
  calc
    _ ≤ ∑ S : RootedTorusSupport v n, R * W (encode S) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [countTerm, S.property.2.1]
      exact lifted_weight (he S).1 (he S).2
    _ = R * ∑ B ∈ Finset.univ.image encode, W B := by
      rw [← Finset.mul_sum, Finset.sum_image hi.injOn]
    _ ≤ R * (∑ B : T, W B) := by
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_) hr
      intro B _ _
      unfold W boxTurnWeight
      positivity
    _ ≤ R * (A * contourPrefactor n * (1.05 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hh n) hr
    _ = countScale A turnSeam L n := by
      unfold R countScale
      rw [inv_pow]
      field_simp

end PEPSProofs.BiasConstant
