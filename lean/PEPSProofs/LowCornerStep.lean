import PEPSProofs.LowCornerStepPrice
import PEPSProofs.LowCornerGeometryTorus
import PEPSProofs.LowCornerTableCheck

/-! The distance induction for the three normalized low-dimensional
frontier estimates in `fd:sec:lowcorner`. Only the Gaussian local inequalities
in `LocalBounds` are inputs to this recursion. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} {c : Cut G} {x w : V} {E : Cut G → ℝ}

private theorem base_step (grid : Grid G) (dims : Pair D p) (bounds : LocalBounds D p w E)
    {t : ℕ} (ht : t ≤ 1) (c : Cut G) :
    E c ≤ 15 * (rate : ℝ) ^ t * (weight D p c : ℝ) := by
  have hr : 0 ≤ (rate : ℝ) := by norm_num [rate]
  by_cases h : c.selected.Nonempty
  · have hpos : 0 < (labels c (sites c)).card := by
      rw [labels, Multiset.card_map]
      exact Finset.card_pos.mpr (h.image _)
    have hf : (3 : ℝ) / 10 ≤ (factor D (labels c (sites c)) : ℝ) := by
      simpa using Rat.cast_le (K := ℝ) |>.mpr ((factor_facts dims _ (labels_le grid c (sites c))).2.1 hpos)
    have h0 : (4 : ℝ) ≤ 15 * (rate : ℝ) ^ t * (3 / 10) := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> norm_num [rate]
    have hp : (0 : ℝ) ≤ product D p c (sites c) :=
      Rat.cast_nonneg.mpr (product_pos grid dims le_rfl).le
    have hi : E c ≤ 4 * (product D p c (sites c) : ℝ) := by
      simpa only [product, sites, localHaar, Rat.cast_prod] using bounds.initial c
    refine hi.trans ((mul_le_mul_of_nonneg_right
      (h0.trans (mul_le_mul_of_nonneg_left hf (by positivity))) hp).trans_eq ?_)
    rw [weight, Rat.cast_mul]
    ring
  · exact (bounds.empty _ (Finset.not_nonempty_iff_eq_empty.mp h)).trans
      (mul_nonneg (by positivity) (Rat.cast_nonneg.mpr (weight_bounds grid dims c).1))

private theorem detached_step (grid : Grid G) (dims : Pair D p) (bounds : LocalBounds D p w E)
    (hfar : c.Far w 2) (hx : x ∈ sites c) (he : c.freshNeighbors x = ∅)
    {K : ℝ} (hK : 0 ≤ K)
    (ih : E (c.child x ∅ true) ≤ K * (weight D p (c.child x ∅ true) : ℝ)) :
    E c ≤ (rate : ℝ) * K * (weight D p c : ℝ) := by
  have h0 : 0 ≤ (localHaar D p c x : ℝ) := Rat.cast_nonneg.mpr (local_bounds grid dims hx).1.le
  have hd : (localHaar D p c x : ℝ) * (weight D p (c.child x ∅ true) : ℝ) ≤
      (rate : ℝ) * (weight D p c : ℝ) := by
    exact_mod_cast detached_weight grid dims hx he
  refine (bounds.detached c x hfar (mem_sites.mp hx) he).trans
    ((mul_le_mul_of_nonneg_left ih h0).trans ?_)
  rw [mul_left_comm, mul_comm (rate : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hd hK

theorem distance_induction (grid : Grid G) (dims : Pair D p) (bounds : LocalBounds D p w E)
    (t : ℕ) (c : Cut G) (hfar : c.Far w t) :
    E c ≤ 15 * (rate : ℝ) ^ t * (weight D p c : ℝ) := by
  have hr : 0 ≤ (rate : ℝ) := by norm_num [rate]
  induction t generalizing c with
  | zero => exact base_step grid dims bounds (by decide) c
  | succ t ih =>
    by_cases ht : t = 0
    · exact base_step grid dims bounds (by omega) c
    have hf : c.Far w 2 := fun e he ↦ (show 2 ≤ t + 1 by omega).trans (hfar e he)
    by_cases hn : c.selected.Nonempty
    · obtain ⟨x, hx, hm⟩ := select_root hn
      let K := 15 * (rate : ℝ) ^ t
      have hK : 0 ≤ K := by unfold K; positivity
      have hc (J : Finset V) (keep : Bool) :
          E (c.child x J keep) ≤ K * (weight D p (c.child x J keep) : ℝ) :=
        ih _ (c.child_far w x t hfar (mem_sites.mp hx) J keep)
      rw [pow_succ, ← mul_assoc 15, mul_comm (15 * _)]
      by_cases he : (c.freshNeighbors x).Nonempty
      · exact contact_step grid dims bounds hf hx hm he (fun _ h ↦ checkGrade_eq dims h) hK hc
      · exact detached_step grid dims bounds hf hx (Finset.not_nonempty_iff_eq_empty.mp he) hK
          (hc ∅ true)
    · exact (bounds.empty _ (Finset.not_nonempty_iff_eq_empty.mp hn)).trans
        (mul_nonneg (by positivity) (Rat.cast_nonneg.mpr (weight_bounds grid dims c).1))

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The stronger estimate with the state-dependent frontier weight. -/
theorem projected_weight_decay (dims : Pair D p) (w : TorusVertex L L)
    (E : Cut (torusGraph L L) → ℝ) (bounds : LocalBounds D p w E)
    (t : ℕ) (c : Cut (torusGraph L L)) (hfar : c.Far w t) :
    E c ≤ 15 * (rate : ℝ) ^ t * (weight D p c : ℝ) := by
  exact distance_induction torus_grid dims bounds t c hfar

/-- Projected squared error at distance `t`, uniformly over the cut and
the number and arrangement of selected legs. -/
theorem projected_frontier_decay (dims : Pair D p) (w : TorusVertex L L)
    (E : Cut (torusGraph L L) → ℝ) (bounds : LocalBounds D p w E)
    (t : ℕ) (c : Cut (torusGraph L L)) (hfar : c.Far w t) :
    E c ≤ 15 * (rate : ℝ) ^ t := by
  have hw : (weight D p c : ℝ) ≤ 1 := by
    exact_mod_cast (weight_bounds torus_grid dims c).2
  have hr : 0 ≤ (rate : ℝ) := by norm_num [rate]
  exact (projected_weight_decay dims w E bounds t c hfar).trans (mul_le_of_le_one_right
    (by positivity) hw)

end PEPSProofs.LowCorner
