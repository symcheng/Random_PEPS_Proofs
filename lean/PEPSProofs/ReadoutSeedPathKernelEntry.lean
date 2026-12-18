import PEPSProofs.ReadoutSeedPathKernel

/-! Entrywise form of the actual path contraction with all three exposed
registers and an arbitrary exterior row register. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {D : ℕ} {E F H R : Type*}
  [Fintype E] [Fintype F] [Fintype H] [Fintype R] [DecidableEq R]

theorem seedPathKernel_entry
    (ψ : EuclideanSpace ℂ (E × (F × (H × R))))
    (x : EuclideanSpace ℂ (E × SeedPathLeaf D))
    (y : EuclideanSpace ℂ (F × SeedPathCenter D))
    (z : EuclideanSpace ℂ (H × SeedPathLeaf D))
    (o : SeedPathPhysical × R) :
    seedTripleVector ψ.ofLp seedPathKernel x y z o =
      ∑ b : E × (F × H), ψ (b.1, b.2.1, b.2.2, o.2) *
        ∑ k : Fin D × Fin D,
          x (b.1, o.1.2.1, k.1) * y (b.2.1, o.1.1, k) * z (b.2.2, o.1.2.2, k.2) := by
  let A := E × SeedPathLeaf D
  let B := F × SeedPathCenter D
  let C := H × SeedPathLeaf D
  let U := SeedPathLeaf D
  let W := SeedPathCenter D
  let e : ((E × (F × H)) × (W × (U × U))) ≃ (A × (B × C)) :=
    { toFun := fun s ↦ ((s.1.1, s.2.2.1), (s.1.2.1, s.2.1), s.1.2.2, s.2.2.2)
      invFun := fun s ↦ ((s.1.1, s.2.1.1, s.2.2.1), s.2.1.2, s.1.2, s.2.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let f (s : A × (B × C)) :=
    ∑ r : R, ψ (s.1.1, s.2.1.1, s.2.2.1, r) *
      seedPathKernel o (s.1.2, s.2.1.2, s.2.2.2) r * x s.1 * y s.2.1 * z s.2.2
  have hf : seedTripleVector ψ.ofLp seedPathKernel x y z o = ∑ s : A × (B × C), f s := by
    change (∑ a : A, ∑ b : B, ∑ c : C, f (a, b, c)) = _
    simp only [Fintype.sum_prod_type]
  rw [hf, ← e.sum_comp]
  simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, U, W, SeedPathLeaf, SeedPathCenter]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
    Finset.sum_congr rfl fun b₃ _ ↦ ?_
  rw [Finset.sum_eq_single o.1.1]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_eq_single o.1.2.1]
    · rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single o.1.2.2]
        · rw [Finset.sum_eq_single k₂]
          · rw [Finset.sum_eq_single o.2]
            · simp only [seedPathKernel, and_self, ite_true, mul_one]
              ring
            · intro r _ hr; simp [seedPathKernel, hr]
            · simp
          · intro j _ hj; simp [seedPathKernel, hj]
          · simp
        · intro q _ hq; simp [seedPathKernel, hq]
        · simp
      · intro i _ hi; simp [seedPathKernel, hi]
      · simp
    · intro p _ hp; simp [seedPathKernel, hp]
    · simp
  · intro s _ hs; simp [seedPathKernel, hs]
  · simp

end PEPSProofs.ReadoutBorn
