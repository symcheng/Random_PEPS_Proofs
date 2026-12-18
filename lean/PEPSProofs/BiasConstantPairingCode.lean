import PEPSProofs.BiasConstantPartialBounds
import PEPSProofs.BiasConstantWickMatching
import Mathlib.Tactic.FinCases

/-! Encode an actual partial Wick matching into the enumerated spin model.
The domain and range need not coincide. -/

noncomputable section

namespace PEPSProofs.BiasConstant

open PartialSpin

abbrev Pair4 := PartialPairing (Fin 4)

/-- Each of the two original pairs must touch the support. -/
def MeetsBoth (p : Pair4) : Prop :=
  (0 ∈ used p ∨ 1 ∈ used p) ∧ (2 ∈ used p ∨ 3 ∈ used p)

def arrow (p : Pair4) (i : Fin 4) : ℕ :=
  if h : i ∈ p.1 then (p.2.2 ⟨i, h⟩).val.val + 1 else 0

theorem arrow_ne_zero (p : Pair4) (i : Fin 4) : arrow p i ≠ 0 ↔ i ∈ p.1 := by
  unfold arrow
  split <;> simp_all

theorem arrow_bound (p : Pair4) (i : Fin 4) : arrow p i ≤ 4 := by
  unfold arrow
  split
  · exact (p.2.2 _).val.isLt
  · decide

theorem arrow_apply (p : Pair4) (i : p.1) :
    arrow p i.val = (p.2.2 i).val.val + 1 := by
  rw [arrow, dite_eq_left i.property]

theorem mem_range_iff_arrow (p : Pair4) (j : Fin 4) :
    j ∈ p.2.1 ↔ ∃ i, arrow p i = j.val + 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := p.2.2.surjective ⟨j, h⟩
    exact ⟨i, by rw [arrow_apply, hi]⟩
  · rintro ⟨i, hi⟩
    have h := (arrow_ne_zero p i).mp (by omega)
    have he : (p.2.2 ⟨i, h⟩).val = j :=
      Fin.ext (Nat.add_right_cancel ((arrow_apply p ⟨i, h⟩).symm.trans hi))
    exact he ▸ (p.2.2 ⟨i, h⟩).property

theorem arrow_injective : Function.Injective arrow := by
  rintro ⟨s,t,e⟩ ⟨s',t',e'⟩ h
  have hs : s = s' := by
    ext i
    exact (arrow_ne_zero ⟨s,t,e⟩ i).symm.trans
      ((show arrow ⟨s,t,e⟩ i ≠ 0 ↔ arrow ⟨s',t',e'⟩ i ≠ 0 by rw [h]).trans
        (arrow_ne_zero ⟨s',t',e'⟩ i))
  subst s'
  have ht : t = t' := by
    ext j
    exact (mem_range_iff_arrow ⟨s,t,e⟩ j).trans
      ((show (∃ i, arrow ⟨s,t,e⟩ i = j.val + 1) ↔ ∃ i, arrow ⟨s,t',e'⟩ i = j.val + 1 by
          rw [h]).trans (mem_range_iff_arrow ⟨s,t',e'⟩ j).symm)
  subst t'
  have he : e = e' := by
    ext i
    have hi := congrFun h i.val
    rw [arrow_apply ⟨s,t,e⟩ i, arrow_apply ⟨s,t,e'⟩ i] at hi
    exact Nat.add_right_cancel hi
  rw [he]

theorem arrow_distinct (p : Pair4) {i j : Fin 4} (h : i ≠ j) :
    arrow p i = 0 ∨ arrow p i ≠ arrow p j := by
  refine or_iff_not_imp_left.mpr ?_
  intro hi he
  have hi' := (arrow_ne_zero p i).mp hi
  have hj' := (arrow_ne_zero p j).mp (he ▸ hi)
  have hm := (arrow_apply p ⟨i, hi'⟩).symm.trans (he.trans (arrow_apply p ⟨j, hj'⟩))
  exact h (congrArg Subtype.val (p.2.2.injective
    (Subtype.ext (Fin.ext (Nat.add_right_cancel hm)))))

def pairingCode (p : Pair4) : ℕ :=
  125 * arrow p 0 + 25 * arrow p 1 + 5 * arrow p 2 + arrow p 3

theorem pairingCode_spec (p : Pair4) :
    pairingCode p < 625 ∧ pairingCode p / 125 = arrow p 0 ∧
    pairingCode p / 25 % 5 = arrow p 1 ∧ pairingCode p / 5 % 5 = arrow p 2 ∧
    pairingCode p % 5 = arrow p 3 := by
  have h₀ := arrow_bound p 0
  have h₁ := arrow_bound p 1
  have h₂ := arrow_bound p 2
  have h₃ := arrow_bound p 3
  unfold pairingCode
  omega

theorem digits_pairingCode (p : Pair4) {α : Type} (f : ℕ → ℕ → ℕ → ℕ → α) :
    digits f (pairingCode p) = f (arrow p 0) (arrow p 1) (arrow p 2) (arrow p 3) := by
  obtain ⟨_, h₀, h₁, h₂, h₃⟩ := pairingCode_spec p
  rw [digits, h₀, h₁, h₂, h₃]

theorem pairingCode_injective : Function.Injective pairingCode := by
  intro p q he
  apply arrow_injective
  funext i
  obtain ⟨_, h₀, h₁, h₂, h₃⟩ := pairingCode_spec p
  obtain ⟨_, g₀, g₁, g₂, g₃⟩ := pairingCode_spec q
  rw [he] at h₀ h₁ h₂ h₃
  fin_cases i
  · exact h₀.symm.trans g₀
  · exact h₁.symm.trans g₁
  · exact h₂.symm.trans g₂
  · exact h₃.symm.trans g₃

private theorem used_iff (p : Pair4) (j : Fin 4) :
    j ∈ used p ↔ arrow p j ≠ 0 ∨ arrow p 0 = j.val + 1 ∨ arrow p 1 = j.val + 1 ∨
      arrow p 2 = j.val + 1 ∨ arrow p 3 = j.val + 1 := by
  rw [used, Finset.mem_union, ← arrow_ne_zero, mem_range_iff_arrow]
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  rfl

/-- The table accepts every matching which can touch both replicas. -/
theorem pairingCode_mem {p : Pair4} (hp : MeetsBoth p) :
    pairingCode p ∈ codes := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (pairingCode_spec p).1, ?_⟩
  rw [digits_pairingCode]
  let a := arrow p 0
  let b := arrow p 1
  let c := arrow p 2
  let d := arrow p 3
  let ok := fun u v : ℕ ↦ u == 0 || u != v
  change (ok a b && ok a c && ok a d && ok b c && ok b d && ok c d &&
    (a != 0 || b != 0 || c == 1 || c == 2 || d == 1 || d == 2) &&
    (c != 0 || d != 0 || a == 3 || a == 4 || b == 3 || b == 4)) = true
  simp only [ok, a, b, c, d, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨arrow_distinct p (by decide), arrow_distinct p (by decide)⟩,
    arrow_distinct p (by decide)⟩, arrow_distinct p (by decide)⟩, arrow_distinct p (by decide)⟩,
    arrow_distinct p (by decide)⟩, ?_⟩, ?_⟩
  · have h := hp.1
    rw [used_iff, used_iff] at h
    norm_num at h
    omega
  · have h := hp.2
    rw [used_iff, used_iff] at h
    norm_num at h
    omega

abbrev ActivePair := {p : Pair4 // MeetsBoth p}

private theorem exists_spin (p : ActivePair) :
    ∃ x : Spin, data x = site (pairingCode p.val) := by
  apply List.mem_iff_get.mp
  exact List.mem_map.mpr ⟨_, pairingCode_mem p.property, rfl⟩

def encodePair : ActivePair ↪ Spin where
  toFun p := (exists_spin p).choose
  inj' := by
    intro p q he
    have hs := (exists_spin p).choose_spec.symm.trans
      ((congrArg data he).trans (exists_spin q).choose_spec)
    exact Subtype.ext (pairingCode_injective (congrArg Site.code hs))

theorem data_encodePair (p : ActivePair) :
    data (encodePair p) = site (pairingCode p.val) := by
  exact (exists_spin p).choose_spec

theorem size_encodePair (p : ActivePair) : (data (encodePair p)).size = p.val.1.card := by
  have h (i : Fin 4) : min (arrow p.val i) 1 = if i ∈ p.val.1 then 1 else 0 := by
    by_cases hi : i ∈ p.val.1 <;> simp [arrow, hi]
  have he : (∑ i : Fin 4, min (arrow p.val i) 1) = p.val.1.card := by
    simp_rw [h]
    simp
  rw [data_encodePair, site, digits_pairingCode]
  simpa only [Fin.sum_univ_four] using he

end PEPSProofs.BiasConstant
