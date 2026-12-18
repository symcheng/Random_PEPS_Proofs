import PEPSProofs.CheckerboardSevenSpliceVector
import PEPSProofs.CheckerboardSevenSpliceCharge

/-! Read the same squared contraction from either end of a single internal bond. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B J E O N : Type*} [Fintype B] [Fintype J] [Fintype E] [Fintype O] [Fintype N]

def pairEnergy (A : O → E × Unit → ℂ) (C : N → E × B → ℂ) (ψ : Input B J) :=
  energy C (attach ψ (emission A vacuum))

theorem pair_exchange (A : O → E × Unit → ℂ) (C : N → E × B → ℂ) (ψ : Input B J) :
    pairEnergy A C ψ = energy A (attach vacuum (emission C ψ)) := by
  rw [pairEnergy, energy_eq, energy_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [attach, emission, vacuum, PiLp.toLp_apply, Fintype.sum_unique, one_mul,
    mul_one, Finset.sum_mul]
  refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_)
  ring

def relabelBond {P F : Type*} (e : F ≃ E) (A : O → E × P → ℂ) (o : O) (t : F × P) :=
  A o (e t.1,t.2)

theorem pair_reindex {F : Type*} [Fintype F] (e : F ≃ E)
    (A : O → E × Unit → ℂ) (C : N → E × B → ℂ) (ψ : Input B J) :
    pairEnergy A C ψ = pairEnergy (relabelBond e A) (relabelBond e C) ψ := by
  rw [pairEnergy, pairEnergy, energy_eq, energy_eq]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun o _ ↦
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← e.sum_comp]
  rfl

theorem pair_replace {M P : Type*} [Fintype M] [Fintype P]
    (A : O → E × Unit → ℂ) (C : N → E × B → ℂ) (ψ : Input B J)
    (A' : M → E × Unit → ℂ) (C' : P → E × B → ℂ) (a b : ℝ)
    (hA : ∀ w : Input (E × Unit) ((P × J) × Unit), energy A w = energy A' w / b)
    (hC : ∀ w : Input (E × B) ((O × Unit) × J), energy C w = energy C' w / a) :
    pairEnergy A C ψ = pairEnergy A' C' ψ / (a * b) := by
  rw [pairEnergy, hC, ← pairEnergy, pair_exchange, hA, ← pair_exchange, ← div_mul_eq_div_div, mul_comm b]

end PEPSProofs.ReadoutBorn.SevenBoundary
