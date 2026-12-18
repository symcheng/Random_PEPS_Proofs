import PEPSProofs.ReadoutWick
import PEPSProofs.ReadoutWickCentered

/-! The physical labels in a Wick term and the matching of the virtual labels. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs.ReadoutBorn

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Sum over physical rows consistent with a fixed Wick permutation, with one
weight for each copy. -/
def wickMixedPhysicalFactor (w : J → Fin 2 → ℝ) (π : Equiv.Perm J) : ℝ :=
  ∑ s : J → Fin 2, if ∀ j, s (π j) = s j then ∏ j, w j (s j) else 0

abbrev wickPhysicalFactor (w : Fin 2 → ℝ) (π : Equiv.Perm J) : ℝ :=
  wickMixedPhysicalFactor (fun _ ↦ w) π

theorem wickMixedPhysicalFactor_nonneg {w : J → Fin 2 → ℝ}
    (hw : ∀ j s, 0 ≤ w j s) (π : Equiv.Perm J) : 0 ≤ wickMixedPhysicalFactor w π := by
  unfold wickMixedPhysicalFactor
  refine Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ ↦ hw j (s j)
  · exact le_rfl

/-- At a root with mixed effects, dropping the row constraints gives the product
of the total weights of the individual copies. -/
theorem wickMixedPhysicalFactor_le_one {w : J → Fin 2 → ℝ} (hw : ∀ j s, 0 ≤ w j s)
    (hsum : ∀ j, ∑ s, w j s = 1) (π : Equiv.Perm J) : wickMixedPhysicalFactor w π ≤ 1 := by
  classical
  calc
    _ ≤ ∑ s : J → Fin 2, ∏ j, w j (s j) := by
      unfold wickMixedPhysicalFactor
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg fun j _ ↦ hw j (s j)
    _ = ∏ j, ∑ s, w j s := (Fintype.prod_sum w).symm
    _ = 1 := by simp [hsum]

private theorem wickPhysical_pair_eq_sum_sq (w : Fin 2 → ℝ) (hw : ∑ s, w s = 1)
    {a b : J} (hab : a ≠ b) :
    (∑ f : J → Fin 2, if f a = f b then ∏ k, w (f k) else 0) = ∑ s, w s ^ 2 := by
  classical
  have hsplit (s : Fin 2) :
      (∑ f : J → Fin 2, if f a = s ∧ f b = s then ∏ k, w (f k) else 0) = w s ^ 2 := by
    let g (k : J) (t : Fin 2) := if (k = a ∨ k = b) → t = s then w t else 0
    have hg (f : J → Fin 2) : (∏ k, g k (f k)) =
        if f a = s ∧ f b = s then ∏ k, w (f k) else 0 := by
      unfold g
      rw [Fintype.prod_ite_zero]
      have he : (∀ k, (k = a ∨ k = b) → f k = s) ↔ f a = s ∧ f b = s := by
        constructor
        · exact fun h ↦ ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
        · rintro ⟨ha, hb⟩ k (rfl | rfl) <;> assumption
      simp only [he]
    have hlocal (k : J) : (∑ t, g k t) = if k = a ∨ k = b then w s else 1 := by
      by_cases hk : k = a ∨ k = b
      · simp [g, hk]
      · simp [g, hk, hw]
    have hpair : (Finset.univ.filter fun k : J ↦ k = a ∨ k = b) = {a, b} := by
      ext k
      simp
    calc
      _ = ∑ f : J → Fin 2, ∏ k, g k (f k) := by simp_rw [hg]
      _ = ∏ k, ∑ t, g k t := (Fintype.prod_sum g).symm
      _ = _ := by simp_rw [hlocal]; rw [Finset.prod_ite, hpair]; simp [hab, pow_two]
  rw [← Finset.sum_congr rfl (fun s _ ↦ hsplit s), Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  symm
  rw [Finset.sum_eq_single (f a)]
  · simp [eq_comm]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

theorem wickPhysicalFactor_nonneg {w : Fin 2 → ℝ} (hw : ∀ s, 0 ≤ w s) (π : Equiv.Perm J) :
    0 ≤ wickPhysicalFactor w π := wickMixedPhysicalFactor_nonneg (fun _ ↦ hw) π

/-- A moved label already enforces the coincidence of two distinct physical rows.
All the remaining Wick constraints can only reduce this sum. -/
theorem wickPhysicalFactor_le_square {w : Fin 2 → ℝ} (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    {π : Equiv.Perm J} (hπ : π ≠ 1) : wickPhysicalFactor w π ≤ ∑ s, w s ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, π j ≠ j := by
    by_contra! h
    exact hπ (Equiv.ext h)
  calc
    _ ≤ ∑ f : J → Fin 2, if f (π j) = f j then ∏ k, w (f k) else 0 := by
      unfold wickPhysicalFactor wickMixedPhysicalFactor
      refine Finset.sum_le_sum fun f _ ↦ ?_
      by_cases h : ∀ k, f (π k) = f k
      · simp [h]
      · simp only [ite_eq_right h]
        split_ifs
        · exact Finset.prod_nonneg fun k _ ↦ hw (f k)
        · rfl
    _ = _ := wickPhysical_pair_eq_sum_sq w hsum hj

theorem wickPhysicalFactor_le_readoutPurity {V : Type*} (q : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (v : V) {π : Equiv.Perm J} (hπ : π ≠ 1) :
    wickPhysicalFactor (effectWeight q h v) π ≤ purity q :=
  (wickPhysicalFactor_le_square (effectWeight_nonneg hq hq₁ h v) (sum_effectWeight q h v) hπ).trans
    (sum_effectWeight_sq_le_purity q h v)

end PEPSProofs.ReadoutBorn
