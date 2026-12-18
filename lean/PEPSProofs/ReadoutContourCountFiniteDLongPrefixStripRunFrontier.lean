import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripRuns
import Mathlib.Data.Finset.Max

/-! Characterize the crossing edge labels of the processed interval matching. -/

namespace PEPSProofs.ReadoutBorn.Strip

/-- Every processed position belongs to exactly one maximal processed interval. -/
theorem existsUnique_activeRun_covering {active : ℕ → Prop} {size i : ℕ}
    (hZero : ¬ active 0) (hi : i < size) (hActive : active i) :
    ∃! p : ℕ × ℕ, ActiveRun active size p.1 p.2 ∧ p.1 ≤ i ∧ i ≤ p.2 := by
  classical
  let left := (Finset.range (i + 1)).filter (fun j => ¬ active j)
  let right := (Finset.Icc (i + 1) size).filter (fun j => j = size ∨ ¬ active j)
  have hLeft : left.Nonempty := ⟨0, by simp [left, hZero]⟩
  have hRight : right.Nonempty := ⟨size, by simp [right, hi]⟩
  let l := left.max' hLeft
  let r := right.min' hRight
  have hl0 : l ∈ Finset.range (i + 1) ∧ ¬ active l := Finset.mem_filter.mp (Finset.max'_mem left hLeft)
  have hr0 : r ∈ Finset.Icc (i + 1) size ∧ (r = size ∨ ¬ active r) :=
    Finset.mem_filter.mp (Finset.min'_mem right hRight)
  have hl_lt : l < i := by
    have hl_le : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl0.1)
    exact lt_of_le_of_ne hl_le (fun he => hl0.2 (he.symm ▸ hActive))
  have hr_lt : i < r := (Finset.mem_Icc.mp hr0.1).1
  have hr_le : r ≤ size := (Finset.mem_Icc.mp hr0.1).2
  have hRun : ActiveRun active size (l + 1) (r - 1) := by
    refine ⟨by omega, by omega, ?_, Or.inr ?_, ?_⟩
    · intro k hk₁ hk₂
      by_contra hn
      by_cases hki : k ≤ i
      · have hMem : k ∈ left := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
        have hle : k ≤ l := Finset.le_max' left _ hMem
        omega
      · have hMem : k ∈ right := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr hn⟩
        have hle : r ≤ k := Finset.min'_le right _ hMem
        omega
    · simpa only [Nat.add_sub_cancel] using hl0.2
    · rw [show r - 1 + 1 = r by omega]
      exact hr0.2
  refine ⟨(l + 1, r - 1), ⟨hRun, by omega, by omega⟩, ?_⟩
  intro p hp
  rcases activeRun_separated hp.1 hRun with ⟨h₁, h₂⟩ | hSep | hSep
  · exact Prod.ext h₁ h₂
  · have := hp.2.2
    omega
  · have := hp.2.1
    omega

/-- A contour edge crosses the processed region exactly when one of
its endpoints is processed. The last edge points back to inactive zero. -/
def CrossesActive (active : ℕ → Prop) (size edge : ℕ) : Prop :=
  (active edge ∧ ¬ (edge + 1 < size ∧ active (edge + 1))) ∨
    (¬ active edge ∧ edge + 1 < size ∧ active (edge + 1))

/-- An edge incident to a processed interval is a crossing edge exactly
when it is the incoming or outgoing endpoint of the interval. -/
theorem crossesActive_iff_runPort {active : ℕ → Prop} {size edge : ℕ}
    (hZero : ¬ active 0) (he : edge < size) :
    CrossesActive active size edge ↔
      ∃ a b, ActiveRun active size a b ∧ (edge = a - 1 ∨ edge = b) := by
  constructor
  · rintro (⟨hActive, hNext⟩ | ⟨hInactive, hNext, hNextActive⟩)
    · obtain ⟨⟨a, b⟩, ⟨hRun, hA, hB⟩, _⟩ := existsUnique_activeRun_covering hZero he hActive
      have hb : edge = b := by
        by_contra hne
        exact hNext ⟨by have := hRun.2.1; omega, hRun.2.2.1 _ (by omega) (by omega)⟩
      exact ⟨a, b, hRun, Or.inr hb⟩
    · obtain ⟨⟨a, b⟩, ⟨hRun, hA, hB⟩, _⟩ := existsUnique_activeRun_covering hZero hNext hNextActive
      have ha : edge + 1 = a := by
        by_contra hne
        exact hInactive (hRun.2.2.1 _ (by omega) (by omega))
      exact ⟨a, b, hRun, Or.inl (by omega)⟩
  · rintro ⟨a, b, hRun, hEnd | hEnd⟩
    · have ha : a ≠ 0 := fun hz => hZero (hRun.2.2.1 0 (by omega) (by omega))
      have hInactive := hRun.2.2.2.1.resolve_left ha
      have hActive := hRun.2.2.1 a le_rfl hRun.1
      have hab := hRun.1
      have hb := hRun.2.1
      exact Or.inr ⟨hEnd ▸ hInactive, by omega, by rwa [show edge + 1 = a by omega]⟩
    · subst edge
      refine Or.inl ⟨hRun.2.2.1 b hRun.1 le_rfl, ?_⟩
      rintro ⟨hNext, hActive⟩
      exact (hRun.2.2.2.2.resolve_left (by omega)) hActive

private theorem mem_exposed_runPairs {edge : ℕ} {runs : List (ℕ × ℕ)} :
    edge ∈ exposed (runPairs runs) ↔ ∃ a b, (a, b) ∈ runs ∧ (edge = a - 1 ∨ edge = b) := by
  induction runs with
  | nil => simp [runPairs, exposed]
  | cons head runs ih =>
    obtain ⟨a, b⟩ := head
    simp only [runPairs, List.map_cons, exposed, List.mem_cons, Prod.mk.injEq] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | h | h)
      · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, Or.inl h⟩
      · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, Or.inr h⟩
      · obtain ⟨c, d, hMem, hEnd⟩ := h
        exact ⟨c, d, Or.inr hMem, hEnd⟩
    · rintro ⟨c, d, ⟨rfl, rfl⟩ | hMem, hEnd⟩
      · exact hEnd.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨c, d, hMem, hEnd⟩)

theorem runMatching_port_lt {active : ℕ → Prop} {size edge : ℕ}
    {runs : List (ℕ × ℕ)} (hRuns : ∀ p ∈ runs, ActiveRun active size p.1 p.2)
    (he : edge ∈ (State.pending (runPairs runs)).ports) : edge < size := by
  obtain ⟨a, b, hp, hEnd⟩ := mem_exposed_runPairs.mp he
  have hRun := hRuns (a, b) hp
  have hab : a ≤ b := hRun.1
  have hb : b < size := hRun.2.1
  omega

/-- A matching constructed from all processed runs exposes exactly the
edges crossing between processed and unprocessed contour vertices. -/
theorem mem_runMatching_iff_crossesActive {active : ℕ → Prop} {size edge : ℕ}
    {runs : List (ℕ × ℕ)} (hZero : ¬ active 0) (he : edge < size)
    (hRuns : ∀ p : ℕ × ℕ, p ∈ runs ↔ ActiveRun active size p.1 p.2) :
    edge ∈ (State.pending (runPairs runs)).ports ↔ CrossesActive active size edge := by
  rw [State.ports, mem_exposed_runPairs, crossesActive_iff_runPort hZero he]
  simp only [hRuns]

end PEPSProofs.ReadoutBorn.Strip
