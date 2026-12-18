import PEPSProofs.GaugeGroupingEndpointEmbeddingNorm

/-! Vectorization and zero spectators preserve the endpoint Frobenius norm. -/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

/-- A spectator register fixed to one basis state leaves the endpoint norm unchanged. -/
theorem norm_coreOutput_eq_frobenius {O P S Q : Type*} [Fintype O] [Fintype P] [Fintype S] [Fintype Q]
    [DecidableEq S] (E : O ≃ P × S × Q) (z : S) (M : Matrix Q P ℂ) :
    ‖(WithLp.toLp 2 (fun o : O ↦ if (E o).2.1 = z then M (E o).2.2 (E o).1 else 0)
      : EuclideanSpace ℂ O)‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have hM : ‖M‖ ^ 2 = ∑ q : Q, ∑ p : P, ‖M q p‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two]
  rw [hM, ← E.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ p : P, ∑ q : Q, ‖M q p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hi (v : S) :
          ‖(if v = z then M q p else 0)‖ ^ 2 = if v = z then ‖M q p‖ ^ 2 else 0 := by
        by_cases h : v = z <;> simp [h]
      simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := Finset.sum_comm


end PEPSProofs.GaugeGrouping
