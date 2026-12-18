import PEPSProofs.BiasConstantPairingCode
import PEPSProofs.BiasConstantPartialAssignments

/-! Recover the assignment counts for individual edges and physical
traces from the constraints imposed by a partial pairing. -/

noncomputable section

namespace PEPSProofs.BiasConstant

open PartialSpin

abbrev FourBits := Fin 4 → Fin 2

private def joinFour (f : Fin 4 → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3

private theorem joinFour_bit (f : Fin 4 → ℕ) (j : ℕ) :
    (joinFour f).testBit j = true ↔ ∃ i, (f i).testBit j = true := by
  simp only [joinFour, Nat.testBit_or, Bool.or_eq_true, Fin.exists_fin_succ,
    Fin.exists_fin_zero, or_false, or_assoc]
  rfl

def packBits (a : FourBits) : ℕ :=
  joinFour (fun i ↦ if a i = 0 then 0 else 2 ^ i.val)

theorem packBits_bit (a : FourBits) (j : ℕ) :
    (packBits a).testBit j = true ↔ ∃ i : Fin 4, a i ≠ 0 ∧ i.val = j := by
  rw [packBits, joinFour_bit]
  refine exists_congr fun i ↦ ?_
  by_cases h : a i = 0 <;> simp [h, Nat.testBit_two_pow]

theorem packBits_lt : ∀ a : FourBits, packBits a < 16 := by
  decide +kernel

theorem packBits_injective : Function.Injective packBits := by
  suffices ∀ a b : FourBits, packBits a = packBits b → a = b from fun _ _ ↦ this _ _
  decide +kernel

private def routedBit (p : Pair4) (a : FourBits) (i : Fin 4) : ℕ :=
  if (packBits a).testBit i.val then
    if arrow p i = 0 then 16 else 1 <<< (arrow p i - 1)
  else 0

theorem imageBits_pairing (p : Pair4) (a : FourBits) :
    imageBits (site (pairingCode p)) (packBits a) = joinFour (routedBit p a) := by
  unfold imageBits
  rw [show (site (pairingCode p)).code = pairingCode p by rfl, digits_pairingCode]
  rfl

private theorem routedBit_bit {p : Pair4} {a b : FourBits} (h : Fits p a b)
    (i : Fin 4) (j : ℕ) :
    (routedBit p a i).testBit j = true ↔ a i ≠ 0 ∧ arrow p i = j + 1 := by
  have ht : (packBits a).testBit i.val = true ↔ a i ≠ 0 := by
    rw [packBits_bit]
    exact ⟨fun ⟨k, hk, he⟩ ↦ (Fin.ext he : k = i) ▸ hk, fun hi ↦ ⟨i, hi, rfl⟩⟩
  by_cases hi : a i = 0
  · simp [routedBit, ht, hi]
  have hs : i ∈ p.1 := by
    by_contra hn
    exact hi (h.1 i (Finset.mem_compl.mpr hn))
  have hn := (arrow_ne_zero p i).mpr hs
  rw [routedBit, ite_eq_left (ht.mpr hi), ite_eq_right hn, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun e ↦ ⟨hi, by omega⟩, fun e ↦ by omega⟩

/-- Matched coordinates agree. Every unmatched leg is forced to zero. -/
theorem imageBits_of_fits {p : Pair4} {a b : FourBits} (h : Fits p a b) :
    imageBits (site (pairingCode p)) (packBits a) = packBits b := by
  rw [imageBits_pairing]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, joinFour_bit, packBits_bit]
  simp_rw [routedBit_bit h]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' := (arrow_ne_zero p i).mp (by omega)
    let u : p.1 := ⟨i, hi'⟩
    refine ⟨(p.2.2 u).val, ?_, Nat.add_right_cancel ((arrow_apply p u).symm.trans he)⟩
    rw [h.2.2 u]
    exact hi
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ∈ p.2.1 := by
      by_contra hn
      exact hk (h.2.1 k (Finset.mem_compl.mpr hn))
    obtain ⟨u, hu⟩ := p.2.2.surjective ⟨k, hk'⟩
    refine ⟨u.val, ?_, by rw [arrow_apply, hu]⟩
    rw [← h.2.2 u, hu]
    exact hk

theorem fits_zero_iff {p : Pair4} {a b : FourBits} (h : Fits p a b) :
    a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    funext i
    by_cases hi : i ∈ p.2.1
    · obtain ⟨u, hu⟩ := p.2.2.surjective ⟨i, hi⟩
      simpa [hu, ha] using h.2.2 u
    exact h.2.1 i (Finset.mem_compl.mpr hi)
  · intro hb
    funext i
    by_cases hi : i ∈ p.1
    · simpa [hb] using (h.2.2 ⟨i, hi⟩).symm
    exact h.1 i (Finset.mem_compl.mpr hi)

theorem fits_mem_assignments (p : ActivePair) {a b : FourBits} (h : Fits p.val a b)
    (ha : a ≠ 0) :
    (packBits a, packBits b) ∈ assignments (data (encodePair p)) := by
  rw [data_encodePair, mem_assignments]
  have hne : packBits a ≠ 0 := fun he ↦
    ha (packBits_injective (he.trans (show 0 = packBits 0 by decide +kernel)))
  exact ⟨Nat.pos_of_ne_zero hne, Nat.le_of_lt_succ (packBits_lt a),
    (imageBits_of_fits h).symm, packBits_lt b⟩

theorem diagonal_mem_assignments {a : FourBits} (ha : a ≠ 0) :
    (packBits a, packBits a) ∈ assignments (site 194) := by
  revert a
  decide +kernel

private theorem card_le_common {Z : Type*} (A : Finset Z) (x y : Site) (f : Z → ℕ × ℕ)
    (hi : Function.Injective f)
    (hf : ∀ z ∈ A, f z ∈ assignments x ∧ f z ∈ assignments y) :
    A.card ≤ common x y := by
  unfold common
  rw [← List.toFinset_card_of_nodup ((assignments_nodup x).filter _)]
  refine Finset.card_le_card_of_injOn f ?_ hi.injOn
  intro z hz
  obtain ⟨hx, hy⟩ := hf z hz
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx, List.contains_iff_mem.mpr hy⟩)

abbrev BondBits := FourBits × FourBits

def markedChoices (p q : ActivePair) : Finset BondBits :=
  Finset.univ.filter fun z ↦ z ≠ 0 ∧ Fits p.val z.1 z.2 ∧ Fits q.val z.1 z.2

theorem markedChoices_le (p q : ActivePair) :
    (markedChoices p q).card ≤ common (data (encodePair p)) (data (encodePair q)) := by
  refine card_le_common _ _ _ (fun z ↦ (packBits z.1, packBits z.2))
    (fun a b h ↦ Prod.ext (packBits_injective (Prod.mk.inj h).1)
      (packBits_injective (Prod.mk.inj h).2)) ?_
  intro z hz
  obtain ⟨hn, hp, hq⟩ := (Finset.mem_filter.mp hz).2
  have ha : z.1 ≠ 0 := fun he ↦ hn (Prod.ext he ((fits_zero_iff hp).mp he))
  exact ⟨fits_mem_assignments p hp ha, fits_mem_assignments q hq ha⟩

def physicalChoices (p : ActivePair) : Finset FourBits :=
  Finset.univ.filter fun a ↦ Fits p.val a a

theorem physicalChoices_le (p : ActivePair) :
    (physicalChoices p).card ≤ 1 + common (data (encodePair p)) (site 194) := by
  have h0 : 0 ∈ physicalChoices p := by simp [physicalChoices, Fits]
  rw [← Finset.card_erase_add_one h0, Nat.add_comm]
  apply Nat.add_le_add_left
  refine card_le_common _ _ _ (fun a ↦ (packBits a, packBits a))
    (fun a b h ↦ packBits_injective (Prod.mk.inj h).1) ?_
  intro a ha
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
  exact ⟨fits_mem_assignments p (Finset.mem_filter.mp hm).2 hne, diagonal_mem_assignments hne⟩

end PEPSProofs.BiasConstant
