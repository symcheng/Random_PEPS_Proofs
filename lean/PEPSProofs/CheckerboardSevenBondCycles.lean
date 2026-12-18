import PEPSProofs.CheckerboardSevenBondTrace
import PEPSProofs.ReadoutWickEightSymmetry

/-! All sixteen free subsets by a single permutation on two banks of eight slots.
Free slots cross to the opposite endpoint and identity slots stay at their endpoint. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
variable {D : ℕ} [NeZero D]

abbrev Wires := Fin 8 ⊕ Fin 8

def cross (P : Pattern) : Wires → Wires
  | .inl j => if pairOf j ∈ P then .inr j else .inl j
  | .inr j => if pairOf j ∈ P then .inl j else .inr j

theorem cross_involutive (P : Pattern) : Function.Involutive (cross P) := by
  rintro (j | j) <;> by_cases hj : pairOf j ∈ P <;> simp [cross, hj]

def wiring (x y : WickEightSpin) (P : Pattern) : Equiv.Perm Wires :=
  (cross_involutive P).toPerm.trans (Equiv.sumCongr x y.symm)

omit [NeZero D] in
theorem wire_match (x y : WickEightSpin) (P : Pattern) (f : Wires → Fin D) (j : Fin 8) :
    linked P j (f (.inl (x j)), f (.inl j)) (f (.inr j), f (.inr (y.symm j))) ↔
      f (wiring x y P (.inl j)) = f (.inl j) ∧
      f (wiring x y P (.inr j)) = f (.inr j) := by
  change _ ↔ f (Equiv.sumCongr x y.symm (cross P (.inl j))) = _ ∧
    f (Equiv.sumCongr x y.symm (cross P (.inr j))) = _
  by_cases hj : pairOf j ∈ P <;> simp [cross, linked, hj, Prod.mk.injEq, eq_comm, and_comm]

omit [NeZero D] in
theorem wire_invariant (x y : WickEightSpin) (P : Pattern) (f : Wires → Fin D) :
    (∀ j, linked P j (f (.inl (x j)), f (.inl j)) (f (.inr j), f (.inr (y.symm j)))) ↔
      ∀ u, f (wiring x y P u) = f u := by
  constructor
  · rintro h (j | j)
    · exact ((wire_match x y P f j).mp (h j)).1
    exact ((wire_match x y P f j).mp (h j)).2
  exact fun h j ↦ (wire_match x y P f j).mpr ⟨h (.inl j), h (.inr j)⟩

theorem free_wires (x y : WickEightSpin) (P : Pattern) :
    freePairs D x y P =
      ∑ f : Wires → Fin D, if ∀ u, f (wiring x y P u) = f u then scale D P else 0 := by
  let E := Equiv.sumArrowEquivProdArrow (Fin 8) (Fin 8) (Fin D)
  rw [free_trace, ← E.symm.sum_comp (fun f ↦
    if ∀ u, f (wiring x y P u) = f u then scale D P else (0 : ℂ)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact if_congr (wire_invariant x y P (E.symm (a, d))) rfl rfl

def loops (σ : Equiv.Perm Wires) :=
  σ.cycleType.card + (Fintype.card Wires - σ.support.card)

theorem free_cycles (x y : WickEightSpin) (P : Pattern) :
    freePairs D x y P = (D : ℂ) ^ loops (wiring x y P) * scale D P := by
  rw [free_wires, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, wickInvariantFunction_card, Nat.cast_pow, loops]

omit [NeZero D] in
theorem scale_value (D : ℕ) (P : Pattern) :
    scale D P = ((D : ℂ)⁻¹) ^ (16 - 2 * P.card) := by
  rw [scale, ← (finProdFinEquiv (m := 4) (n := 2)).prod_comp (slotWeight D P),
    Fintype.prod_prod_type]
  let f (k : Fin 4) := if k ∈ P then (D : ℂ)⁻¹ else (D : ℂ)⁻¹ * (D : ℂ)⁻¹
  have hk (k : Fin 4) : ∏ b : Fin 2, slotWeight D P (finProdFinEquiv (k, b)) = (f k) ^ 2 := by
    simp only [finProdFinEquiv_pair, slotWeight, pairOf_index, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, f]
  simp_rw [hk]
  rw [Finset.prod_pow, ← Finset.prod_mul_prod_compl P]
  have h₁ : ∏ k ∈ P, f k = ((D : ℂ)⁻¹) ^ P.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k h ↦ ite_eq_left h
  have h₂ : ∏ k ∈ Pᶜ, f k = ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) ^ Pᶜ.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k h ↦ ite_eq_right (Finset.mem_compl.mp h)
  rw [h₁, h₂, ← sq, ← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  have h := Finset.card_le_univ P
  rw [Finset.card_compl, Fintype.card_fin]
  rw [Fintype.card_fin] at h
  omega

def freeValue (D : ℕ) (x y : WickEightSpin) (P : Pattern) : ℚ :=
  (D : ℚ) ^ loops (wiring x y P) / (D : ℚ) ^ (16 - 2 * P.card)

theorem freePairs_value (x y : WickEightSpin) (P : Pattern) :
    freePairs D x y P = (freeValue D x y P : ℂ) := by
  rw [free_cycles, scale_value, freeValue]
  push_cast
  rw [div_eq_mul_inv, inv_pow]

def sectorValue (D : ℕ) (x y : WickEightSpin) (I : Pattern) : ℚ :=
  ∑ P ∈ I.powerset, (-1 : ℚ) ^ (I.card - P.card) * freeValue D x y P

theorem sector_value (x y : WickEightSpin) (I : Pattern) :
    sector D x y I = (sectorValue D x y I : ℂ) := by
  rw [sector_mobius, sectorValue]
  push_cast
  exact Finset.sum_congr rfl fun P _ ↦ congrArg (_ * ·) (freePairs_value x y P)

def kernelValue (D : ℕ) (x y : WickEightSpin) : ℚ :=
  ∑ I : Pattern, |sectorValue D x y I|

/-- Exact rational evaluation of the positive kernel, without matrix entries. -/
theorem kernel_value (x y : WickEightSpin) : kernel D x y = (kernelValue D x y : ℝ) := by
  rw [kernel, kernelValue, Rat.cast_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [sector_value, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]

open TNLean.PEPS (TorusVertex torusGraph)
open ManyBody (Edge)
variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem fourth_le_cycle_kernel (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV)
    (hr : r ∈ S) :
    fourth D h B S r ≤ ENNReal.ofReal (16 * ∑ σ ∈ wickEightSupportFields S,
      price h r σ * ∏ e : Edge Γ, (kernelValue D (σ e.val.1) (σ e.val.2) : ℝ)) := by
  have hb := fourth_le_kernel (D := D) h B S r hr
  have he := kernel_value (D := D)
  simpa only [fieldBound, kernelWeight, he] using hb

end PEPSProofs.ReadoutBorn.CheckerboardSeven
