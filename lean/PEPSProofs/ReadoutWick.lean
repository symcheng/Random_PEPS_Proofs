import PEPSProofs.ReadoutHistory
import PEPSProofs.ReadoutRate
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! Physical trace weights in a Wick permutation for noisy readout. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem sum_effectWeight {V : Type*} (q : ℝ) (h : V → Option (Fin 2)) (v : V) :
    (∑ s : Fin 2, effectWeight q h v s) = 1 := by
  cases hv : h v with
  | none => norm_num [effectWeight, hv]
  | some a =>
    fin_cases a <;> simp [effectWeight, hv, Fin.sum_univ_two, flipWeight]

theorem sum_effectWeight_sq_le_purity {V : Type*} (q : ℝ) (h : V → Option (Fin 2)) (v : V) :
    (∑ s : Fin 2, effectWeight q h v s ^ 2) ≤ purity q := by
  cases hv : h v with
  | none =>
    norm_num [effectWeight, hv, purity]
    nlinarith [sq_nonneg (q - 1 / 2)]
  | some a =>
    fin_cases a <;> simp [effectWeight, hv, Fin.sum_univ_two, flipWeight, purity, add_comm]

theorem sum_effectWeight_pow_le_purity {V : Type*} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (v : V) {k : ℕ} (hk : 2 ≤ k) :
    (∑ s : Fin 2, effectWeight q h v s ^ k) ≤ purity q := by
  have h_nonneg := effectWeight_nonneg hq hq₁ h
  have h_le (s : Fin 2) : effectWeight q h v s ≤ 1 := by
    rw [← sum_effectWeight q h v]
    exact Finset.single_le_sum (fun s _ ↦ h_nonneg v s) (Finset.mem_univ s)
  exact (Finset.sum_le_sum fun s _ ↦ pow_le_pow_of_le_one (h_nonneg v s) (h_le s) hk).trans
    (sum_effectWeight_sq_le_purity q h v)

theorem purity_le_one {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) : purity q ≤ 1 := by
  unfold purity
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hq₁)]

/-- Cycle trace product. The fixed-point traces are one by `sum_effectWeight`,
so only mathlib's nontrivial cycle factors are represented in the product. -/
def physicalCycleWeight {V I : Type*} [Fintype I] [DecidableEq I]
    (q : ℝ) (h : V → Option (Fin 2)) (v : V) (π : Equiv.Perm I) : ℝ :=
  ∏ c ∈ π.cycleFactorsFinset, ∑ s : Fin 2, effectWeight q h v s ^ c.support.card

/-- Every moved permutation pays the purity of the physical effect, whether
the site was previously reported or traced. -/
theorem physicalCycleWeight_le_purity {V I : Type*} [Fintype I] [DecidableEq I]
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : V → Option (Fin 2)) (v : V)
    (π : Equiv.Perm I) (hπ : π ≠ 1) : physicalCycleWeight q h v π ≤ purity q := by
  have h_ne : π.cycleFactorsFinset ≠ ∅ := fun hc ↦ hπ (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp hc)
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h_ne
  let w (c : Equiv.Perm I) := ∑ s : Fin 2, effectWeight q h v s ^ c.support.card
  have hw (e : Equiv.Perm I) (he : e ∈ π.cycleFactorsFinset) : w e ≤ purity q :=
    sum_effectWeight_pow_le_purity hq hq₁ h v
      ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp he).1.two_le_card_support)
  have hw0 (e : Equiv.Perm I) : 0 ≤ w e :=
    Finset.sum_nonneg fun s _ ↦ pow_nonneg (effectWeight_nonneg hq hq₁ h v s) _
  change (∏ e ∈ π.cycleFactorsFinset, w e) ≤ _
  rw [← Finset.prod_erase_mul _ _ hc]
  have h_prod : (∏ e ∈ π.cycleFactorsFinset.erase c, w e) ≤ 1 := by
    calc
      _ ≤ ∏ _ ∈ π.cycleFactorsFinset.erase c, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun e _ ↦ hw0 e)
          (fun e he ↦ (hw e (Finset.mem_of_mem_erase he)).trans (purity_le_one hq hq₁))
      _ = _ := Finset.prod_const_one
  exact (mul_le_mul_of_nonneg_right h_prod (hw0 c)).trans (by simpa only [one_mul] using hw c hc)

end PEPSProofs.ReadoutBorn
