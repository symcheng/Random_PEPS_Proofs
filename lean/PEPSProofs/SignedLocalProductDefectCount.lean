import PEPSProofs.SignedLocalProductUnique

/-! Row and column counts for the multilinear expansion. For a subset D of
sites where the reference constraints are removed, record their five-bit
local tuples plus the wire bit. Two assignments with the same record have
a difference satisfying *all* reference constraints. This is a loss of at
most 32 per removed site, independent of the length of the tube. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped Classical

noncomputable section

variable {r : ℕ} {a c : Bool} {σ σ' : TubePhysical r} {b b' : TubeInput r}
  {q q' : TubeInternal r}

/-- A supported difference with a zero wire bit vanishes if either its
inputs or its outputs vanish. -/
theorem reference_vanishes
    (h : ∀ p, referenceArray r a c p (tubeIndex p σ b q) ≠ 0)
    (hs : wireBit q = 0) (hfix : σ = 0 ∨ b = 0) :
    σ = 0 ∧ b = 0 ∧ q = 0 := by
  obtain ⟨hq, hσ⟩ := reference_unique h
  rw [hs] at hq hσ
  have hb : b = 0 := by
    rcases hfix with hfix | hfix
    · funext k
      rw [tubeEncode_apply] at hσ
      rw [← referenceOutput_boundary b 0 k, ← hσ, hfix]
      rfl
    · exact hfix
  subst b
  refine ⟨hσ.trans ?_, rfl, hq.trans ?_⟩
  · funext p
    simp [tubeEncode_apply, referenceOutput]
  · funext w
    rcases w with ⟨x, y⟩ | ⟨x, y⟩ <;> simp [referenceInside]

theorem reference_record_injective (D : Finset (TubePos r))
    (h : ∀ p ∈ Dᶜ, referenceArray r a c p (tubeIndex p σ b q) ≠ 0)
    (h' : ∀ p ∈ Dᶜ, referenceArray r a c p (tubeIndex p σ' b' q') ≠ 0)
    (hfix : σ = σ' ∨ b = b')
    (he : (wireBit q, fun p : D ↦ tubeIndex p σ b q) =
      (wireBit q', fun p : D ↦ tubeIndex p σ' b' q')) :
    σ = σ' ∧ b = b' ∧ q = q' := by
  obtain ⟨hw, hD⟩ := Prod.mk.inj he
  have hs : wireBit (q - q') = 0 := sub_eq_zero.mpr hw
  have hf : σ - σ' = 0 ∨ b - b' = 0 := hfix.imp sub_eq_zero.mpr sub_eq_zero.mpr
  have hz (p) : referenceArray r a c p (tubeIndex p (σ - σ') (b - b') (q - q')) ≠ 0 := by
    rw [tubeIndex_sub]
    by_cases hp : p ∈ D
    · have hp' : tubeIndex p σ b q = tubeIndex p σ' b' q' := congrFun hD ⟨p, hp⟩
      rw [hp', sub_self]
      exact referenceEntry_zero _ _ _ _ _
    · exact referenceEntry_sub _ _ _ _ _ _ _ (h p (mem_compl.mpr hp)) (h' p (mem_compl.mpr hp))
  simpa only [sub_eq_zero] using reference_vanishes hz hs hf

theorem row_defect_count (a c : Bool) (σ : TubePhysical r) (D : Finset (TubePos r)) :
    (univ.filter (fun j : TubeInput r × TubeInternal r ↦
      ∀ p ∈ Dᶜ, referenceArray r a c p (tubeIndex p σ j.1 j.2) ≠ 0)).card ≤
        2 * Fintype.card TubeIndex ^ D.card := by
  let record (j : TubeInput r × TubeInternal r) : Fin 2 × (D → TubeIndex) :=
    (wireBit j.2, fun p ↦ tubeIndex p σ j.1 j.2)
  rw [← show (univ : Finset (Fin 2 × (D → TubeIndex))).card =
    2 * Fintype.card TubeIndex ^ D.card by simp]
  apply card_le_card_of_injOn record (fun _ _ ↦ mem_univ _)
  intro j hj k hk he
  have h := reference_record_injective D (mem_filter.mp hj).2 (mem_filter.mp hk).2
    (Or.inl rfl) he
  exact Prod.ext h.2.1 h.2.2

theorem col_defect_count (a c : Bool) (b : TubeInput r) (D : Finset (TubePos r)) :
    (univ.filter (fun j : TubePhysical r × TubeInternal r ↦
      ∀ p ∈ Dᶜ, referenceArray r a c p (tubeIndex p j.1 b j.2) ≠ 0)).card ≤
        2 * Fintype.card TubeIndex ^ D.card := by
  let record (j : TubePhysical r × TubeInternal r) : Fin 2 × (D → TubeIndex) :=
    (wireBit j.2, fun p ↦ tubeIndex p j.1 b j.2)
  rw [← show (univ : Finset (Fin 2 × (D → TubeIndex))).card =
    2 * Fintype.card TubeIndex ^ D.card by simp]
  apply card_le_card_of_injOn record (fun _ _ ↦ mem_univ _)
  intro j hj k hk he
  have h := reference_record_injective D (mem_filter.mp hj).2 (mem_filter.mp hk).2
    (Or.inr rfl) he
  exact Prod.ext h.1 h.2.2

end

end PEPSProofs.SignedLocalProduct
