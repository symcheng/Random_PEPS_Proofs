import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Injectivity of ranked-hole encoding. A hole is recorded at the occupied
rank of the cell immediately preceding its first cell. The local placement
rule may depend on the translated hole shape. -/

namespace PEPSProofs.ReadoutBorn

variable {V Shape : Type*} [LinearOrder V]

/-- Number of occupied cells strictly before a given coordinate in scan order. -/
def occupiedRank (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u ↦ u < v).card

theorem occupiedRank_strictMonoOn (S : Finset V) : StrictMonoOn (occupiedRank S) (S : Set V) := by
  intro x hx y _ hxy
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨hvS, hvx⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvS, hvx.trans hxy⟩
  · intro he
    have hMem : x ∈ S.filter (fun v ↦ v < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    have hxMem : x ∈ S.filter (fun v ↦ v < x) := he.symm ▸ hMem
    simp at hxMem

/-- The code of a filled shape associates an optional hole shape to each
occupied rank. The shape fixes a translation once its anchor is known. -/
structure ValidRankedHoles (place : V → Shape → Finset V) (full S : Finset V)
    (code : ℕ → Option Shape) : Prop where
  occupied_subset : S ⊆ full
  placed_missing : ∀ a ∈ S, ∀ shape, code (occupiedRank S a) = some shape → place a shape ⊆ full \ S
  missing_covered : ∀ x ∈ full \ S, ∃ a ∈ S, a < x ∧ ∃ shape,
    code (occupiedRank S a) = some shape ∧ x ∈ place a shape

private theorem contradict_first_missing {place : V → Shape → Finset V} {full S T : Finset V}
    {code : ℕ → Option Shape} (hS : ValidRankedHoles place full S code)
    (hT : ValidRankedHoles place full T code) {x : V} (hxFull : x ∈ full)
    (hxS : x ∉ S) (hxT : x ∈ T) (hPrev : ∀ y, y < x → (y ∈ S ↔ y ∈ T)) : False := by
  obtain ⟨a, ha, hax, shape, hCode, hPlace⟩ := hS.missing_covered x (Finset.mem_sdiff.mpr ⟨hxFull, hxS⟩)
  have ha' := (hPrev a hax).mp ha
  have hRank : occupiedRank S a = occupiedRank T a := by
    unfold occupiedRank
    congr 1
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hMem, hya⟩ ↦ ⟨(hPrev y (hya.trans hax)).mp hMem, hya⟩,
      fun ⟨hMem, hya⟩ ↦ ⟨(hPrev y (hya.trans hax)).mpr hMem, hya⟩⟩
  have hMissing := hT.placed_missing a ha' shape (hRank ▸ hCode) hPlace
  exact (Finset.mem_sdiff.mp hMissing).2 hxT

/-- Same filled shape and hole shapes at the same occupied ranks
determine the same occupied set. -/
theorem occupied_eq_of_ranked_holes {place : V → Shape → Finset V} {full S T : Finset V}
    {code : ℕ → Option Shape} (hS : ValidRankedHoles place full S code)
    (hT : ValidRankedHoles place full T code) : S = T := by
  classical
  by_contra hne
  let M := full.filter fun y ↦ ¬(y ∈ S ↔ y ∈ T)
  have hM : M.Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ S ↔ x ∈ T) := by
      by_contra! h
      exact hne (Finset.ext h)
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, hx⟩⟩
    by_cases h : x ∈ S
    · exact hS.occupied_subset h
    · have h' : x ∈ T := by by_contra hh; exact hx (by simp [h, hh])
      exact hT.occupied_subset h'
  let x := M.min' hM
  have hxM : x ∈ full.filter (fun y ↦ ¬(y ∈ S ↔ y ∈ T)) := M.min'_mem hM
  obtain ⟨hxFull, hMismatch⟩ := Finset.mem_filter.mp hxM
  have hPrev (y : V) (hy : y < x) : y ∈ S ↔ y ∈ T := by
    by_contra hMismatch'
    have hyFull : y ∈ full := by
      by_cases h : y ∈ S
      · exact hS.occupied_subset h
      · have h' : y ∈ T := by by_contra hh; exact hMismatch' (by simp [h, hh])
        exact hT.occupied_subset h'
    exact (not_le_of_gt hy) (M.min'_le y (Finset.mem_filter.mpr ⟨hyFull, hMismatch'⟩))
  by_cases hx : x ∈ S
  · have hx' : x ∉ T := fun ht ↦ hMismatch (by simp [hx, ht])
    exact contradict_first_missing hT hS hxFull hx' hx (fun y hy ↦ (hPrev y hy).symm)
  · have hx' : x ∈ T := by by_contra ht; exact hMismatch (by simp [hx, ht])
    exact contradict_first_missing hS hT hxFull hx hx' hPrev

end PEPSProofs.ReadoutBorn
