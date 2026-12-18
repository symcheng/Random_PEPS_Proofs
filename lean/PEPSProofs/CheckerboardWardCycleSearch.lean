import PEPSProofs.CheckerboardWardCycles

/-! A kernel-checkable cycle counter and the two-copy Haar coefficients.
We first justify the finite search for the orbit relation by bounding
the length of a shortest path. -/

open Matrix PermutationRepresentation TensorPower
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {k : ℕ}

theorem cbWard_cycle_search (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    σ.SameCycle i j ↔ ∃ n : Fin k, (σ ^ (n : ℕ)) i = j := by
  constructor
  · intro h
    have he := h.exists_nat_pow_eq
    let m := Nat.find he
    have hm : (σ ^ m) i = j := Nat.find_spec he
    let f := fun n : Fin (m + 1) ↦ (σ ^ (n : ℕ)) i
    have hne (a b : Fin (m + 1)) (hab : a < b) : f a ≠ f b := by
      intro h
      have hh : (σ ^ (m - b.val + a.val)) i = j := by
        rw [pow_add, Equiv.Perm.mul_apply, show (σ ^ a.val) i = (σ ^ b.val) i from h,
          ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
        exact hm
      exact Nat.find_min he (show m - b.val + a.val < m by omega) hh
    have hf : Function.Injective f := by
      intro a b hab
      exact le_antisymm (le_of_not_gt fun h ↦ hne b a h hab.symm)
        (le_of_not_gt fun h ↦ hne a b h hab)
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    exact ⟨⟨m, hc⟩, hm⟩
  · rintro ⟨n, rfl⟩
    exact Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl σ i)

def cbWardCount (σ : Equiv.Perm (Fin k)) : ℕ :=
  letI : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
    fun i j ↦ decidable_of_iff (∃ n : Fin k, (σ ^ (n : ℕ)) i = j) (cbWard_cycle_search σ i j).symm
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

theorem cbWard_cycles_count (σ : Equiv.Perm (Fin k)) : cbWardCycles σ = cbWardCount σ := by
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
    fun i j ↦ decidable_of_iff (∃ n : Fin k, (σ ^ (n : ℕ)) i = j) (cbWard_cycle_search σ i j).symm
  exact Nat.card_eq_fintype_card (α := Quotient (Equiv.Perm.SameCycle.setoid σ))

abbrev cbWardPair : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem cbWard_pair_cycles :
    cbWardCycles (1 : Equiv.Perm (Fin 2)) = 2 ∧ cbWardCycles cbWardPair = 1 := by
  rw [cbWard_cycles_count, cbWard_cycles_count]
  decide +kernel

theorem cbWard_pair_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, cbWardPair} := by
  decide +kernel

def cbWardPairCoeff (s : ℂ) (σ : Equiv.Perm (Fin 2)) : ℂ :=
  if σ = 1 then 18 / 143 - s else 70 / 143

theorem cbWard_pair_gram (s : ℂ) :
    cbWardWhiteGram cbWardPair 1 s (cbWardPairCoeff s) := by
  have hne : cbWardPair ≠ 1 := by decide
  have hinv : cbWardPair⁻¹ = cbWardPair := by decide
  have hsq : cbWardPair * cbWardPair = 1 := by decide
  intro π
  have hπ : π = 1 ∨ π = cbWardPair := by
    simpa only [cbWard_pair_univ, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ π
  have hnot : (1 : Equiv.Perm (Fin 2)) ∉ ({cbWardPair} : Finset _) := by decide
  rcases hπ with rfl | rfl <;>
    simp only [cbWard_pair_univ, Finset.sum_insert hnot, Finset.sum_singleton,
      cbWardPairCoeff, ↓reduceIte, ite_eq_right hne, hinv, inv_one, one_mul, mul_one, hsq,
      cbWard_pair_cycles.1, cbWard_pair_cycles.2] <;> ring

theorem cbWard_pair_twirl (s : ℂ) :
    unitaryTwirl (cbWardWhiteProbe cbWardPair 1 s) =
      (18 / 143 - s) • (1 : Matrix (Fin 2 → CbWardWhite) (Fin 2 → CbWardWhite) ℂ) +
        (70 / 143 : ℂ) • permOp (copyPerm CbWardWhite 2) cbWardPair := by
  have hne : cbWardPair ≠ 1 := by decide
  rw [(cbWard_white_twirl (by decide) _ _ _ _).mp (cbWard_pair_gram s), cbWard_pair_univ,
    Finset.sum_insert (by decide), Finset.sum_singleton, map_one]
  simp only [cbWardPairCoeff, ↓reduceIte, ite_eq_right hne]

theorem cbWard_pair_prices :
    (∑ σ, ‖cbWardPairCoeff 0 σ‖) = 8 / 13 ∧
      cbWardPairCoeff (1 / 6) cbWardPair = 2 * (6 ^ 2 - 1) / (12 ^ 2 - 1) := by
  have hne : cbWardPair ≠ 1 := by decide
  rw [cbWard_pair_univ, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [cbWardPairCoeff, hne, norm_div]

end PEPSProofs.ReadoutBorn
