import PEPSProofs.ReadoutWickEightRows

/-! Compute the eight-label Cayley length without enumerating permutations. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- The smallest label of each nontrivial cycle, found by at most eight
applications of the input table. -/
def wickEightCycleStarts (f : Fin 8 → Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun x ↦ f x ≠ x ∧ ∀ k : Fin 8, x ≤ (f^[k.val]) x

/-- Subtract one from the moved-label count per nontrivial cycle. This expression
only evaluates the supplied permutation and never uses its inverse. -/
def wickEightLength (f : Fin 8 → Fin 8) : ℕ :=
  (Finset.univ.filter fun x ↦ f x ≠ x).card - (wickEightCycleStarts f).card

private theorem wickEightCycleStarts_card (s : WickEightSpin) :
    (wickEightCycleStarts s).card = s.cycleFactorsFinset.card := by
  classical
  let minSupport (c : WickEightSpin) (hc : c ∈ s.cycleFactorsFinset) : Fin 8 :=
    c.support.min' (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  have hmin (c : WickEightSpin) (hc : c ∈ s.cycleFactorsFinset) : minSupport c hc ∈ c.support :=
    Finset.min'_mem _ _
  have hcycle (c : WickEightSpin) (hc : c ∈ s.cycleFactorsFinset) : s.cycleOf (minSupport c hc) = c :=
    (s.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc _).mpr (hmin c hc) |>.symm
  have hcycle_mem (x : Fin 8) (hx : x ∈ wickEightCycleStarts s) : s.cycleOf x ∈ s.cycleFactorsFinset := by
    exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr
      (Finset.mem_filter.mp hx).2.1)
  refine Finset.card_bij' (fun x _ ↦ s.cycleOf x) minSupport hcycle_mem ?_ ?_ hcycle
  · intro c hc
    let x := minSupport c hc
    have hsupport := Equiv.Perm.mem_cycleFactorsFinset_support_le hc (hmin c hc)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.mem_support.mp hsupport, fun k ↦ ?_⟩
    have hmove : (s ^ k.val) x ∈ c.support := by
      rw [← hcycle c hc]
      exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl.pow_right, hsupport⟩
    have hk : x ≤ (s ^ k.val) x := Finset.min'_le _ _ hmove
    simpa only [Equiv.Perm.coe_pow] using hk
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hmin_le : minSupport (s.cycleOf x) (hcycle_mem x hx) ≤ x := by
      apply Finset.min'_le
      exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, Equiv.Perm.mem_support.mpr hx'.1⟩
    apply le_antisymm hmin_le
    have hm := hmin _ (hcycle_mem x hx)
    obtain ⟨k, hk, hstep⟩ := (Equiv.Perm.mem_support_cycleOf_iff.mp hm).1.exists_pow_eq_of_mem_support
      (Equiv.Perm.mem_support.mpr hx'.1)
    have hbound : (s.cycleOf x).support.card ≤ 8 := by simpa using Finset.card_le_univ (s.cycleOf x).support
    rw [← hstep, Equiv.Perm.coe_pow]
    exact hx'.2 ⟨k, hk.trans_le hbound⟩

/-- The executable length computes the same exponent as the Wick moment. -/
theorem wickEightLength_eq (s : WickEightSpin) : wickEightLength s = wickSpinLength s := by
  unfold wickEightLength wickSpinLength
  rw [wickEightCycleStarts_card, Equiv.Perm.cycleType_def, Multiset.card_map]
  rfl

end PEPSProofs.ReadoutBorn
