import PEPSProofs.CheckerboardEightPeeling
import PEPSProofs.ReadoutWickEightGaugeBoundary

/-! Transport the boundary gauge to the two different endpoint gauges.
Moving to the ambient support degree only enlarges the resulting product. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

variable {V : Type*} [LinearOrder V] {G J : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel J.Adj]

theorem edge_mul (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (a b : V → V → ℝ) :
    supportEdgeProduct J (fun x y ↦ a x y * b x y) S =
      supportEdgeProduct J a S * supportEdgeProduct J b S := by
  unfold supportEdgeProduct
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
  split <;> simp

theorem endpoint_product (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) (f : V → ℝ) :
    supportEdgeProduct J (fun x y ↦ f x * f y) S = ∏ x ∈ S, f x ^ supportDegree J S x := by
  rw [edge_mul J S (fun x _ ↦ f x) (fun _ y ↦ f y)]
  unfold supportEdgeProduct
  rw [Finset.prod_comm (s := S) (t := S) (f := fun x y ↦
    if J.Adj x y ∧ x < y then f y else (1 : ℝ)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← Finset.prod_mul_distrib, supportDegree, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  rcases lt_trichotomy x y with h | h | h
  · simp [h, h.not_gt]
  · subst y
    simp
  · simp [h, h.not_gt, J.adj_comm y x]

def liftFactor (c : Fin 2) (τ : WickSpin) : ℝ := gauge c τ / boundary τ

theorem lift_one (c : Fin 2) (τ : WickSpin) : 1 ≤ liftFactor c τ := by
  exact (one_le_div (by unfold boundary; positivity)).mpr (boundary_bounds c τ).2.1

theorem lift_site (c : Fin 2) (τ : WickSpin) {j d : ℕ} (hj : j ≤ d) (hd : d ≤ 4) :
    boundary τ ^ 4 * liftFactor c τ ^ j ≤ gauge c τ ^ d * boundary τ ^ (4 - d) := by
  have hb : 0 < boundary τ := by unfold boundary; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (lift_one c τ) hj)
    (pow_nonneg hb.le 4)) (le_of_eq ?_)
  rw [liftFactor, div_pow, show boundary τ ^ 4 = boundary τ ^ (4 - d) * boundary τ ^ d by
    rw [← pow_add, Nat.sub_add_cancel hd]]
  field_simp

theorem lift_interior (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (D : ℝ) (color : V → Fin 2) (σ : V → WickSpin) :
    supportEdgeProduct J (fun x y ↦ wickSpinEdgeWeight D (σ x) (σ y) /
        (boundary (σ x) * boundary (σ y))) S =
      (∏ x ∈ S, liftFactor (color x) (σ x) ^ supportDegree J S x) *
        supportEdgeProduct J (fun x y ↦ edge D (color x, σ x) (color y, σ y)) S := by
  rw [← endpoint_product J S (fun x ↦ liftFactor (color x) (σ x)), ← edge_mul]
  refine supportEdgeProduct_congr J S fun x _ y _ ↦ ?_
  have hx := gauge_pos (color x) (σ x)
  have hy := gauge_pos (color y) (σ y)
  simp only [edge, liftFactor]
  field_simp

theorem endpoint_bound {D : ℝ} (hD : 0 ≤ D) (hJ : J ≤ G) (S : Finset V)
    (hd : ∀ x, supportDegree G S x ≤ 4) (color : V → Fin 2) (σ : V → WickSpin) :
    (∏ x ∈ S, boundary (σ x) ^ 4) *
        supportEdgeProduct J (fun x y ↦ wickSpinEdgeWeight D (σ x) (σ y) /
          (boundary (σ x) * boundary (σ y))) S ≤
      (∏ x ∈ S, coeff (color x) (supportDegree G S x) 0 (σ x)) *
        supportEdgeProduct J (fun x y ↦ edge D (color x, σ x) (color y, σ y)) S := by
  rw [lift_interior J S D color σ, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_
    (supportEdgeProduct_nonneg J _ S fun _ _ _ _ ↦ edge_nonneg hD _ _)
  apply Finset.prod_le_prod₀
  · intro x _
    have hx := zero_le_one.trans (lift_one (color x) (σ x))
    positivity
  intro x _
  apply lift_site _ _ _ (hd x)
  apply Finset.card_le_card
  exact fun y hy ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hy).1, hJ (Finset.mem_filter.mp hy).2⟩

end PEPSProofs.ReadoutBorn.CheckerboardEight
