import PEPSProofs.ReadoutWickEightFields
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Count the eight-copy states by excluding permutations that fix an entire pair. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private def pairSlots (P : Finset (Fin 4)) : Finset (Fin 8) :=
  (P ×ˢ Finset.univ).image (fun p : Fin 4 × Fin 2 ↦ wickEightReplicaIndex p.1 p.2)

private theorem pairSlots_card (P : Finset (Fin 4)) : (pairSlots P).card = 2 * P.card := by
  have h : Function.Injective (fun p : Fin 4 × Fin 2 ↦ wickEightReplicaIndex p.1 p.2) := by
    intro p q hpq
    have he := congrArg Fin.val hpq
    change 2 * p.1.val + p.2.val = 2 * q.1.val + q.2.val at he
    have hp := p.2.isLt
    have hq := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  unfold pairSlots
  rw [Finset.card_image_of_injective _ h, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private theorem all_mem_inf {ι A : Type*} [DecidableEq ι] [DecidableEq A] [Fintype A]
    (P : Finset ι) (F : ι → Finset A) (a : A) : a ∈ P.inf F ↔ ∀ p ∈ P, a ∈ F p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih => simp [Finset.inf_insert, ih]

private def fixedPairSpins (j : Fin 4) : Finset WickEightSpin :=
  Finset.univ.filter fun σ ↦ wickEightReplicaIndex j 0 ∉ σ.support ∧ wickEightReplicaIndex j 1 ∉ σ.support

private theorem fixedPairs_card (P : Finset (Fin 4)) : (P.inf fixedPairSpins).card = (8 - 2 * P.card).factorial := by
  classical
  let T := (pairSlots P)ᶜ
  have he : P.inf fixedPairSpins = Finset.univ.filter (fun σ : WickEightSpin ↦ σ.support ⊆ T) := by
    ext σ
    rw [all_mem_inf, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h j hj
      refine Finset.mem_compl.mpr fun hm ↦ ?_
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
      have hf := (Finset.mem_filter.mp (h p.1 (Finset.mem_product.mp hp).1)).2
      rw [← he] at hj
      rcases p with ⟨i, b⟩
      fin_cases b
      · exact hf.1 hj
      · exact hf.2 hj
    · intro h p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hj
        exact (Finset.mem_compl.mp (h hj)) (Finset.mem_image.mpr
          ⟨(p, 0), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, rfl⟩)
      · intro hj
        exact (Finset.mem_compl.mp (h hj)) (Finset.mem_image.mpr
          ⟨(p, 1), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, rfl⟩)
  rw [he, ← Fintype.card_subtype (fun σ : WickEightSpin ↦ σ.support ⊆ T),
    ← Fintype.card_congr (wickPermSupportedEquiv T), Fintype.card_perm, Fintype.card_coe]
  rw [show T.card = (8 - 2 * P.card) by rw [Finset.card_compl, Fintype.card_fin, pairSlots_card]]

/-- The exact number of eight-copy states. Kernel evaluation only checks the
sixteen terms of an inclusion–exclusion sum. -/
theorem wickEightSpinStates_card : wickEightSpinStates.card = 37577 := by
  classical
  have he : Finset.univ.inf (fun p ↦ (fixedPairSpins p)ᶜ) = wickEightSpinStates := by
    ext σ
    rw [all_mem_inf]
    simp [wickEightSpinStates, fixedPairSpins, imp_iff_not_or]
  have hc := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin 4)) fixedPairSpins
  rw [he] at hc
  simp_rw [fixedPairs_card] at hc
  have hn : (∑ P ∈ (Finset.univ : Finset (Fin 4)).powerset,
      (-1 : ℤ) ^ P.card * ((8 - 2 * P.card).factorial : ℤ)) = 37577 := by decide +kernel
  exact_mod_cast hc.trans hn

end PEPSProofs.ReadoutBorn
