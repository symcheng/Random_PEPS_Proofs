import PEPSProofs.CheckerboardSevenFanPending

/-! Contract the left purification, retaining every right-side spectator. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B P J Q O N E Y : Type*} [Fintype B] [Fintype P] [Fintype J] [Fintype Q]
  [Fintype O] [Fintype N] [Fintype E] [Fintype Y]

def emission (A : O → E × B → ℂ) (ψ : Input B J) : Input E (O × J) :=
  WithLp.toLp 2 fun t ↦ ∑ b, ψ (b,t.2.2) * A t.2.1 (t.1,b)

omit [Fintype O] [Fintype N] [Fintype J] [Fintype Q] [Fintype Y] in
theorem emission_entry (A : O → E × B → ℂ) (C : N → E × P → ℂ)
    (H : Y → B × P → ℂ) (u : O × N ≃ Y)
    (h : ∀ o n b p, H (u (o,n)) (b,p) = ∑ e, A o (e,b) * C n (e,p))
    (ψ : Input B J) (φ : Input P Q) (o : O) (n : N) (j : J) (q : Q) :
    (∑ t, attach φ ψ (t,(j,q)) * H (u (o,n)) t) =
      ∑ t, attach φ (emission A ψ) (t,((o,j),q)) * C n t := by
  simp only [Fintype.sum_prod_type, h, emission, attach, PiLp.toLp_apply,
    Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ e, ∑ b, ∑ p, ψ (b,j) * φ (p,q) * (A o (e,b) * C n (e,p)) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem emission_energy (A : O → E × B → ℂ) (C : N → E × P → ℂ)
    (H : Y → B × P → ℂ) (u : O × N ≃ Y)
    (h : ∀ o n b p, H (u (o,n)) (b,p) = ∑ e, A o (e,b) * C n (e,p))
    (ψ : Input B J) (φ : Input P Q) :
    energy H (attach φ ψ) = energy C (attach φ (emission A ψ)) := by
  rw [energy_eq, energy_eq, ← u.sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun o _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have he := emission_entry A C H u h ψ φ o n j q
  simp only [Fintype.sum_prod_type] at he
  rw [he]

omit [Fintype P] [Fintype Q] [Fintype N] [Fintype Y] in
theorem emission_measurable {X : Type*} [MeasurableSpace X] {A : X → O → E × B → ℂ}
    (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (ψ : Input B J) :
    Measurable (fun x ↦ emission (A x) ψ) := by
  unfold emission
  apply (PiLp.continuous_toLp 2 (fun _ : E × (O × J) ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ ?_
  exact Finset.measurable_fun_sum _ fun b _ ↦ measurable_const.mul (hA t.2.1 (t.1,b))

def expose (A : O → E × B → ℂ) (o : E × O) (b : B) := A o.2 (o.1,b)

/-- With the outgoing labels exposed, the sender pays exactly its full norm. -/
theorem emission_norm (A : O → E × B → ℂ) (ψ : Input B J) :
    ‖emission A ψ‖ ^ 2 = energy (expose A) ψ := by
  rw [EuclideanSpace.norm_sq_eq, energy_eq]
  simp only [Fintype.sum_prod_type]
  rfl

end PEPSProofs.ReadoutBorn.SevenBoundary
