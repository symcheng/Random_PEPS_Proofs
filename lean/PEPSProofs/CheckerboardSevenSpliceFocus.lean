import PEPSProofs.CheckerboardSevenSpliceFront

/-! Keep the marked virtual index and one active physical row pair in the same bundle. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {E F I J L O : Type*} {D : ℕ}
  [Fintype E] [Fintype F] [Fintype I] [Fintype J] [Fintype L] [Fintype O]

theorem sum_active (q : (Fin 2 ⊕ I) × J ≃ L) (f : L → ℝ)
    (hz : ∀ i j, f (q (.inr i,j)) = 0) :
    (∑ l, f l) = ∑ p : Fin 2 × J, f (q (.inl p.1,p.2)) := by
  rw [← q.sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hz, Finset.sum_const_zero, add_zero]

def focus (e : E ≃ F × Fin D) (q : (Fin 2 ⊕ I) × J ≃ L) (v : Input E L) : Bundle F J D :=
  WithLp.toLp 2 fun t ↦ v (e.symm (t.1,t.2.2.2),q (.inl t.2.2.1,t.2.1))

omit [Fintype E] [Fintype F] [Fintype I] [Fintype J] [Fintype L] in
theorem focus_entry (e : E ≃ F × Fin D) (q : (Fin 2 ⊕ I) × J ≃ L) (v : Input E L)
    (b : F × Fin D) (p : Fin 2 × J) :
    spin 1 (focus e q v) (b,p) = carry e v (b,q (.inl p.1,p.2)) := by
  change ((1 : Matrix (Leg D) (Leg D) ℂ)ᴴ *ᵥ
    (strand (focus e q v) b.1 p.2).ofLp) (p.1,b.2) = _
  rw [Matrix.conjTranspose_one, Matrix.one_mulVec]
  rfl

omit [Fintype E] in
theorem focus_energy (e : E ≃ F × Fin D) (q : (Fin 2 ⊕ I) × J ≃ L) (v : Input E L) (hz : ∀ b i j, v (b,q (.inr i,j)) = 0) (A : O → F × Fin D → ℂ) :
    energy A (carry e v) = energy A (spin 1 (focus e q v)) := by
  rw [energy_eq, energy_eq]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp_rw [focus_entry]
  refine sum_active q (fun l ↦ ‖∑ b, carry e v (b,l) * A o b‖ ^ 2) ?_
  intro i j
  simp [carry, hz]

theorem focus_norm (e : E ≃ F × Fin D) (q : (Fin 2 ⊕ I) × J ≃ L) (v : Input E L) (hz : ∀ b i j, v (b,q (.inr i,j)) = 0) :
    ‖focus e q v‖ = ‖v‖ := by
  rw [← spin_norm (1 : Rotation D), ← carry_norm e v, eq_comm,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [focus_entry]
  refine sum_active q (fun l ↦ ‖carry e v (b,l)‖ ^ 2) ?_
  intro i j
  simp [carry, hz]

omit [Fintype I] in
theorem measurable_focus (e : E ≃ F × Fin D) (q : (Fin 2 ⊕ I) × J ≃ L) :
    Measurable (focus e q) := by
  unfold focus
  apply (PiLp.continuous_toLp 2 (fun _ : F × J × Leg D ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ ?_
  exact (PiLp.continuous_apply 2 (fun _ : E × L ↦ ℂ)
    (e.symm (t.1,t.2.2.2),q (.inl t.2.2.1,t.2.1))).measurable

end PEPSProofs.ReadoutBorn.SevenBoundary
