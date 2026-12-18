import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripClosure

/-! Before the last vertex of a simple contour is scanned, index the
contour from that unprocessed vertex. Its processed pieces are maximal
intervals of the resulting linear order. Activating one position changes
only the intervals that meet it. -/

namespace PEPSProofs.ReadoutBorn.Strip

/-- A maximal consecutive interval of processed positions. -/
def ActiveRun (active : ℕ → Prop) (size first last : ℕ) : Prop :=
  first ≤ last ∧ last < size ∧
    (∀ i, first ≤ i → i ≤ last → active i) ∧
    (first = 0 ∨ ¬ active (first - 1)) ∧
    (last + 1 = size ∨ ¬ active (last + 1))

/-- Activate one position in the contour's linear order. -/
def activate (active : ℕ → Prop) (atIndex : ℕ) (i : ℕ) : Prop := i = atIndex ∨ active i

/-- A run after activating a vertex is either unchanged and disjoint
from that vertex, or the join of its left and right pieces through the
new vertex. The left or right piece may be empty. -/
theorem activeRun_activate_iff {active : ℕ → Prop} {size a b x : ℕ}
    (hx : x < size) (hInactive : ¬ active x) :
    ActiveRun (activate active x) size a b ↔
      (ActiveRun active size a b ∧ x + 1 ≠ a ∧ x ≠ b + 1) ∨
      (a ≤ x ∧ x ≤ b ∧
        ((a = x ∧ (x = 0 ∨ ¬ active (x - 1))) ∨ (a < x ∧ ActiveRun active size a (x - 1))) ∧
        ((b = x ∧ (x + 1 = size ∨ ¬ active (x + 1))) ∨ (x < b ∧ ActiveRun active size (x + 1) b))) := by
  constructor
  · rintro ⟨hab, hb, hInterior, hLeft, hRight⟩
    have hLeftOld : a = 0 ∨ ¬ active (a - 1) := hLeft.imp_right fun hn ha => hn (Or.inr ha)
    have hRightOld : b + 1 = size ∨ ¬ active (b + 1) := hRight.imp_right fun hn ha => hn (Or.inr ha)
    by_cases hNew : a ≤ x ∧ x ≤ b
    · refine Or.inr ⟨hNew.1, hNew.2, ?_, ?_⟩
      · by_cases hax : a = x
        · exact Or.inl ⟨hax, hax ▸ hLeftOld⟩
        · have hlt : a < x := by omega
          refine Or.inr ⟨hlt, by omega, by omega, ?_, hLeftOld, Or.inr ?_⟩
          · intro i hia hix
            exact (hInterior i hia (by omega)).resolve_left (by omega)
          · rwa [show x - 1 + 1 = x by omega]
      · by_cases hbx : b = x
        · exact Or.inl ⟨hbx, hbx ▸ hRightOld⟩
        · have hlt : x < b := by omega
          refine Or.inr ⟨hlt, by omega, hb, ?_, Or.inr ?_, hRightOld⟩
          · intro i hix hib
            exact (hInterior i (by omega) hib).resolve_left (by omega)
          · rwa [Nat.add_sub_cancel x 1]
    · refine Or.inl ⟨⟨hab, hb, ?_, hLeftOld, hRightOld⟩, ?_, ?_⟩
      · intro i hia hib
        exact (hInterior i hia hib).resolve_left (by omega)
      · intro he
        rcases hLeft with hZero | hn
        · omega
        · exact hn (Or.inl (by omega))
      · intro he
        rcases hRight with hEnd | hn
        · omega
        · exact hn (Or.inl he.symm)
  · rintro (⟨⟨hab, hb, hInterior, hLeft, hRight⟩, hax, hbx⟩ | ⟨ha, hb, hLeft, hRight⟩)
    · refine ⟨hab, hb, fun i hia hib => Or.inr (hInterior i hia hib), ?_, ?_⟩
      · rcases hLeft with ha | hn
        · exact Or.inl ha
        · by_cases ha : a = 0
          · exact Or.inl ha
          · exact Or.inr fun he => (he.resolve_left (by omega)) |> hn
      · rcases hRight with hb | hn
        · exact Or.inl hb
        · exact Or.inr fun he => hn (he.resolve_left (Ne.symm hbx))
    · have hEnd : b < size := hRight.elim (fun h => h.1 ▸ hx) (fun h => h.2.2.1)
      have hLeftOld : a = 0 ∨ ¬ active (a - 1) := hLeft.elim
        (fun ⟨he, h⟩ => he.symm ▸ h) (fun h => h.2.2.2.2.1)
      have hRightOld : b + 1 = size ∨ ¬ active (b + 1) := hRight.elim
        (fun ⟨he, h⟩ => he.symm ▸ h) (fun h => h.2.2.2.2.2)
      refine ⟨by omega, hEnd, ?_, ?_, ?_⟩
      · intro i hia hib
        by_cases he : i = x
        · exact Or.inl he
        · apply Or.inr
          by_cases hix : i < x
          · rcases hLeft with ⟨hax, _⟩ | ⟨_, hRun⟩
            · omega
            · exact hRun.2.2.1 i hia (by omega)
          · rcases hRight with ⟨hbx, _⟩ | ⟨_, hRun⟩
            · omega
            · exact hRun.2.2.1 i (by omega) hib
      · rcases hLeftOld with he | hn
        · exact Or.inl he
        · by_cases he : a = 0
          · exact Or.inl he
          · exact Or.inr fun h => hn (h.resolve_left (by omega))
      · rcases hRightOld with he | hn
        · exact Or.inl he
        · exact Or.inr fun h => hn (h.resolve_left (by omega))

/-- Index a contour from its last unprocessed vertex. Once all other
vertices are processed, there is exactly one remaining open component. -/
theorem activeRun_before_last {active : ℕ → Prop} {size a b : ℕ} (hSize : 1 < size)
    (hActive : ∀ i, i < size → (active i ↔ i ≠ 0)) :
    ActiveRun active size a b ↔ a = 1 ∧ b = size - 1 := by
  constructor
  · rintro ⟨hab, hb, hIn, hLeft, hRight⟩
    have hA : a ≠ 0 := (hActive a (by omega)).mp (hIn a le_rfl hab)
    have hLeftEnd : a = 1 := by
      rcases hLeft with hz | hn
      · contradiction
      · by_contra he
        exact hn ((hActive (a - 1) (by omega)).mpr (by omega))
    have hRightEnd : b = size - 1 := by
      rcases hRight with he | hn
      · omega
      · by_contra he
        exact hn ((hActive (b + 1) (by omega)).mpr (by omega))
    exact ⟨hLeftEnd, hRightEnd⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by omega, by omega, ?_, Or.inr ?_, Or.inl (by omega)⟩
    · intro i hi hEnd
      exact (hActive i (by omega)).mpr (by omega)
    · exact fun h => (hActive 0 (by omega)).mp h rfl

private theorem activeRun_ordered {active : ℕ → Prop} {size a b c d : ℕ}
    (h₁ : ActiveRun active size a b) (h₂ : ActiveRun active size c d) (hac : a ≤ c) :
    (a = c ∧ b = d) ∨ b + 1 < c := by
  obtain ⟨hab, hb, hIn₁, _, hRight₁⟩ := h₁
  obtain ⟨hcd, hd, hIn₂, hLeft₂, hRight₂⟩ := h₂
  by_cases hSep : b + 1 < c
  · exact Or.inr hSep
  · left
    have he : a = c := by
      by_contra hne
      have h := hIn₁ (c - 1) (by omega) (by omega)
      exact hLeft₂.elim (fun h₀ => by omega) (fun hn => hn h)
    refine ⟨he, ?_⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hbd | hdb
    · have h := hIn₂ (b + 1) (by omega) (by omega)
      exact hRight₁.elim (fun hs => by omega) (fun hn => hn h)
    · have h := hIn₁ (d + 1) (by omega) (by omega)
      exact hRight₂.elim (fun hs => by omega) (fun hn => hn h)

/-- Distinct processed pieces have an unprocessed position between them. -/
theorem activeRun_separated {active : ℕ → Prop} {size a b c d : ℕ}
    (h₁ : ActiveRun active size a b) (h₂ : ActiveRun active size c d) :
    (a = c ∧ b = d) ∨ b + 1 < c ∨ d + 1 < a := by
  rcases le_total a c with h | h
  · exact (activeRun_ordered h₁ h₂ h).imp_right Or.inl
  · rcases activeRun_ordered h₂ h₁ h with ⟨ha, hb⟩ | hSep
    · exact Or.inl ⟨ha.symm, hb.symm⟩
    · exact Or.inr (Or.inr hSep)

/-- A processed interval from `a` through `b` has contour edge labels
`a - 1` and `b` at its ends. Position zero remains inactive. -/
def runPairs (runs : List (ℕ × ℕ)) : List (ℕ × ℕ) := runs.map fun (a, b) => (a - 1, b)

private theorem mem_runPorts {x : ℕ} {runs : List (ℕ × ℕ)}
    (h : x ∈ exposed (runPairs runs)) : ∃ a b, (a, b) ∈ runs ∧ (x = a - 1 ∨ x = b) := by
  induction runs with
  | nil => simp [runPairs, exposed] at h
  | cons p runs ih =>
    obtain ⟨a, b⟩ := p
    simp only [runPairs, List.map_cons, exposed, List.mem_cons] at h
    rcases h with ha | hb | hTail
    · exact ⟨a, b, List.mem_cons_self, Or.inl ha⟩
    · exact ⟨a, b, List.mem_cons_self, Or.inr hb⟩
    · obtain ⟨c, d, hc, he⟩ := ih hTail
      exact ⟨c, d, List.mem_cons_of_mem _ hc, he⟩

/-- The actual processed components satisfy the distinct-port invariant
when recorded as strip matching pairs. -/
theorem runPairs_valid {active : ℕ → Prop} {size : ℕ} {runs : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hUnique : runs.Nodup)
    (hRuns : ∀ p ∈ runs, ActiveRun active size p.1 p.2) :
    (State.pending (runPairs runs)).Valid := by
  induction runs with
  | nil => exact List.nodup_nil
  | cons p runs ih =>
    obtain ⟨a, b⟩ := p
    have hHere : ActiveRun active size a b := hRuns (a, b) List.mem_cons_self
    have hTail := fun q hq => hRuns q (List.mem_cons_of_mem _ hq)
    have hTwo := List.nodup_cons.mp hUnique
    have ha : 0 < a := by
      by_contra h
      have he : a = 0 := by omega
      subst a
      exact hZero (hHere.2.2.1 0 le_rfl (Nat.zero_le _))
    have hPair : (a - 1) ≠ b := by have := hHere.1; omega
    have hFresh : ∀ x, (x = a - 1 ∨ x = b) → x ∉ exposed (runPairs runs) := by
      intro x hx hMem
      obtain ⟨c, d, hMem', hx'⟩ := mem_runPorts hMem
      have hThere : ActiveRun active size c d := hTail (c, d) hMem'
      have hc : 0 < c := by
        by_contra h
        have he : c = 0 := by omega
        subst c
        exact hZero (hThere.2.2.1 0 le_rfl (Nat.zero_le _))
      rcases activeRun_separated hHere hThere with ⟨hAC, hBD⟩ | hSep | hSep
      · subst c
        subst d
        exact hTwo.1 hMem'
      · have hAB := hHere.1
        have hCD := hThere.1
        omega
      · have hAB := hHere.1
        have hCD := hThere.1
        omega
    change ((a - 1) :: b :: exposed (runPairs runs)).Nodup
    exact List.nodup_cons.mpr ⟨by
      rw [List.mem_cons]
      exact not_or.mpr ⟨hPair, hFresh _ (Or.inl rfl)⟩,
      List.nodup_cons.mpr ⟨hFresh _ (Or.inr rfl), ih hTwo.2 hTail⟩⟩

/-- Joining the actual last two ports closes the matching at the last
vertex of the contour. -/
theorem advance_last_run_closes {active : ℕ → Prop} {size a b : ℕ} (hSize : 1 < size)
    (hActive : ∀ i, i < size → (active i ↔ i ≠ 0)) (hRun : ActiveRun active size a b) :
    advance (.pending (runPairs [(a, b)])) (.joinPaths (size - 1) 0) = some .closed := by
  obtain ⟨rfl, rfl⟩ := (activeRun_before_last hSize hActive).mp hRun
  exact (advance_join_closed_iff _ _ _).mpr (Or.inr rfl)

end PEPSProofs.ReadoutBorn.Strip
