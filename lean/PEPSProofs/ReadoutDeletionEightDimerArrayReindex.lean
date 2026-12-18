import PEPSProofs.ReadoutDeletionEightDimerPure

/-! The squared purified output in the bilinear Gaussian dimer registers. -/

open Matrix
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {E F L R C C₁ C₂ K : Type*}
  [Fintype E] [Fintype F] [Fintype L] [Fintype R]
  [Fintype C] [Fintype C₁] [Fintype C₂] [Fintype K]

/-- Store the open exterior purification in the two endpoint registers,
retaining its auxiliary coordinate. -/
def readoutDimerBoundarySource (e : L ≃ E × F) :
    EuclideanSpace ℂ (L × R) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (E × (F × R)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

private theorem readoutDimerBoundarySource_apply
    (e : L ≃ E × F) (ψ : EuclideanSpace ℂ (L × R)) (l : E) (f : F) (r : R) :
    readoutDimerBoundarySource e ψ (l, f, r) = ψ (e.symm (l, f), r) := by
  rfl

private def dimerOutputReindex (e : C ≃ C₁ × C₂) :
    C × ((Fin 2 × Fin 2) × R) ≃ (Fin 2 × C₁) × ((Fin 2 × C₂) × R) where
  toFun x := ((x.2.1.1, (e x.1).1), (x.2.1.2, (e x.1).2), x.2.2)
  invFun y := (e.symm (y.1.2, y.2.1.2), (y.1.1, y.2.1.1), y.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Collecting the two closed-label registers into the output rows
gives the squared norm of the bilinear dimer output. -/
theorem readoutDimer_purified_array_eq_norm
    (openLabels : L ≃ E × F) (closedLabels : C ≃ C₁ × C₂)
    (ψ : EuclideanSpace ℂ (L × R)) (c : ℂ)
    (x : EuclideanSpace ℂ (E × ((Fin 2 × C₁) × K)))
    (y : EuclideanSpace ℂ (F × ((Fin 2 × C₂) × K))) :
    (∑ s : C, ∑ o : Fin 2 × Fin 2, ∑ r : R,
        ‖∑ t : L, ψ (t, r) *
          (c * ∑ k : K, x ((openLabels t).1, (o.1, (closedLabels s).1), k) *
            y ((openLabels t).2, (o.2, (closedLabels s).2), k))‖ ^ 2) =
      ‖readoutDimerVector (readoutDimerBoundarySource openLabels ψ).ofLp c x y‖ ^ 2 := by
  let e := dimerOutputReindex (R := R) closedLabels
  let Z := readoutDimerVector (readoutDimerBoundarySource openLabels ψ).ofLp c x y
  have hEntry (s : C) (o : Fin 2 × Fin 2) (r : R) :
      (∑ t : L, ψ (t, r) *
        (c * ∑ k : K, x ((openLabels t).1, (o.1, (closedLabels s).1), k) *
          y ((openLabels t).2, (o.2, (closedLabels s).2), k))) = Z (e (s, o, r)) := by
    rw [← openLabels.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Z, e, dimerOutputReindex, readoutDimerVector, PiLp.toLp_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    change ψ (openLabels.symm (l, f), r) * (c * _) =
      readoutDimerBoundarySource openLabels ψ (l, f, r) * c * _ * _
    rw [readoutDimerBoundarySource_apply]
    change _ = ψ (openLabels.symm (l, f), r) * c *
      x (l, (o.1, (closedLabels s).1), k) * y (f, (o.2, (closedLabels s).2), k)
    ring
  simp_rw [hEntry]
  rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp]
  simp only [Fintype.sum_prod_type, Z]

/-- A scalar factor on the bilinear contraction scales its squared
norm by the scalar's squared modulus. -/
theorem readoutDimerVector_norm_sq_scale {I J : Type*} [Fintype I] [Fintype J]
    (ψ : E × (F × R) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (E × (I × K))) (y : EuclideanSpace ℂ (F × (J × K))) :
    ‖readoutDimerVector ψ c x y‖ ^ 2 = ‖c‖ ^ 2 * ‖readoutDimerVector ψ 1 x y‖ ^ 2 := by
  have h : readoutDimerVector ψ c x y = c • readoutDimerVector ψ 1 x y := by
    ext o
    simp only [readoutDimerVector, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h, norm_smul, mul_pow]

end PEPSProofs.ReadoutBorn
