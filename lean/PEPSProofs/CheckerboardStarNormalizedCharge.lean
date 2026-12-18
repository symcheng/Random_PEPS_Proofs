import PEPSProofs.CheckerboardStarPlanarCheckedRow

/-! Relate the one-site cavity inequality to the normalized error used
by the witness induction. Both matrix and scalar child values are
scaled by the same positive normalization. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An unmeasured site on the black sublattice can use the black
tariffs even before rounding the ordinary two-row prices. -/
theorem ordinaryLeBlackExact : ∀ i c : Fin 4, i.val + 1 + c.val ≤ 4 →
    let a := rationalTariff false (i.val + 1) c.val
    let b := rationalTariff true (i.val + 1) c.val
    a.haar ≤ b.haar ∧ a.detached ≤ b.detached ∧ a.matrix ≤ b.matrix ∧
      a.scalar ≤ b.scalar ∧ a.cross ≤ b.cross ∧ a.signed ≤ b.signed := by
  decide +kernel

theorem discountedDeletionCharge_smul (c : Cut G) (black : V → Bool) (x : V)
    (kind : PlanarDeletionKind) (v u : Inputs c x → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    discountedDeletionCharge c black x kind (fun J ↦ t * v J) (fun J ↦ t * u J) =
      t * discountedDeletionCharge c black x kind v u := by
  have hSum (f : Inputs c x → ℝ) :
      (∑ J, t * f J / (inputDivisor c x J : ℝ)) =
        t * ∑ J, f J / (inputDivisor c x J : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ mul_div_assoc _ _ _
  have hWeighted (f : Inputs c x → ℝ) :
      (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
        (∑ J, t * f J / (inputDivisor c x J : ℝ)) =
      t * ((∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
        (∑ J, f J / (inputDivisor c x J : ℝ))) := by
    rw [hSum]
    exact mul_left_comm _ _ _
  have hSqrt (X Y : ℝ) : Real.sqrt ((t * X) * (t * Y)) = t * Real.sqrt (X * Y) := by
    rw [show (t * X) * (t * Y) = t ^ 2 * (X * Y) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  cases kind
  · unfold discountedDeletionCharge
    ring
  · simp only [discountedDeletionCharge, hSum]
    ring
  · unfold discountedDeletionCharge
    dsimp only
    rw [hWeighted u, hSum v, hSqrt]
    ring

/-- Dividing the raw error at distance `k` by `C * ρ^k` produces the
discounted local inequality required by the checked witness, at the
same rate `ρ = 99999 / 100000` used by its integer ledger. -/
theorem normalizedDeletionCharge_le_of_step (c : Cut G) (black : V → Bool) (x : V)
    (kind : PlanarDeletionKind) (v u : Inputs c x → ℝ) (parent C : ℝ) (k : ℕ)
    (hC : 0 < C)
    (hRaw : parent ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x kind v u) :
    let ρ := (99999 / 100000 : ℝ)
    parent / (C * ρ ^ (k + 1)) ≤ discountedDeletionCharge c black x kind
      (fun J ↦ v J / (C * ρ ^ k)) (fun J ↦ u J / (C * ρ ^ k)) := by
  intro ρ
  have hρ : 0 < ρ := by dsimp [ρ]; norm_num
  have hScale : 0 < C * ρ ^ k := mul_pos hC (pow_pos hρ _)
  change parent ≤ ρ * discountedDeletionCharge c black x kind v u at hRaw
  simp only [div_eq_inv_mul]
  rw [discountedDeletionCharge_smul c black x kind v u (C * ρ ^ k)⁻¹ (inv_nonneg.mpr hScale.le)]
  refine (mul_le_mul_of_nonneg_left hRaw
    (inv_nonneg.mpr (mul_pos hC (pow_pos hρ _)).le)).trans_eq ?_
  rw [pow_succ, ← mul_assoc]
  field_simp [hC.ne', hρ.ne', hScale.ne']

end PEPSProofs.ReadoutBorn.CheckerboardStar
