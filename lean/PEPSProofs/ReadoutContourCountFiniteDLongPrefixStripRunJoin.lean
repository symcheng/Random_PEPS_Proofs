import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripRunFrontier

/-! Activating a position between two processed pieces replaces their runs
by the combined interval. Every other maximal run remains unchanged. -/

namespace PEPSProofs.ReadoutBorn.Strip

theorem activeRun_activate_join_iff {active : ℕ → Prop} {size x left right a b : ℕ}
    (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ActiveRun active size left (x - 1)) (hRight : ActiveRun active size (x + 1) right) :
    ActiveRun (activate active x) size a b ↔
      (ActiveRun active size a b ∧ (a, b) ≠ (left, x - 1) ∧ (a, b) ≠ (x + 1, right)) ∨
      (a = left ∧ b = right) := by
  have hLeftActive := hLeft.2.2.1 (x - 1) hLeft.1 le_rfl
  have hRightActive := hRight.2.2.1 (x + 1) le_rfl hRight.1
  have hRightInBounds : x + 1 < size := lt_of_le_of_lt hRight.1 hRight.2.1
  rw [activeRun_activate_iff hxSize hInactive]
  apply or_congr
  · constructor
    · rintro ⟨hRun, hStart, hEnd⟩
      refine ⟨hRun, ?_, ?_⟩
      · intro he
        have := congrArg Prod.snd he
        omega
      · intro he
        exact hStart (congrArg Prod.fst he).symm
    · rintro ⟨hRun, hOtherLeft, hOtherRight⟩
      refine ⟨hRun, ?_, ?_⟩
      · intro he
        rcases activeRun_separated hRun hRight with ⟨hA, hB⟩ | hSep | hSep
        · exact hOtherRight (Prod.ext hA hB)
        · have := hRun.1
          omega
        · have := hRight.1
          omega
      · intro he
        rcases activeRun_separated hRun hLeft with ⟨hA, hB⟩ | hSep | hSep
        · exact hOtherLeft (Prod.ext hA hB)
        · have := hLeft.1
          omega
        · have := hRun.1
          omega
  · constructor
    · rintro ⟨_, _, hL, hR⟩
      refine ⟨?_, ?_⟩
      · rcases hL with ⟨rfl, hEmpty⟩ | ⟨_, hPart⟩
        · exact (hEmpty.resolve_left hx.ne') hLeftActive |>.elim
        · rcases activeRun_separated hPart hLeft with ⟨hA, _⟩ | hSep | hSep
          · exact hA
          · have := hLeft.1
            omega
          · have := hPart.1
            omega
      · rcases hR with ⟨rfl, hEmpty⟩ | ⟨_, hPart⟩
        · exact (hEmpty.resolve_left hRightInBounds.ne) hRightActive |>.elim
        · rcases activeRun_separated hPart hRight with ⟨_, hB⟩ | hSep | hSep
          · exact hB
          · have := hPart.1
            omega
          · have := hRight.1
            omega
    · rintro ⟨rfl, rfl⟩
      have hlt := hLeft.1
      have hgt := hRight.1
      exact ⟨by omega, by omega, Or.inr ⟨by omega, hLeft⟩, Or.inr ⟨by omega, hRight⟩⟩

private theorem sameRunStart {active : ℕ → Prop} {size a b c : ℕ}
    (h₁ : ActiveRun active size a b) (h₂ : ActiveRun active size a c) : b = c := by
  rcases activeRun_separated h₁ h₂ with ⟨_, h⟩ | h | h
  · exact h
  · have := h₁.1
    omega
  · have := h₂.1
    omega

private theorem sameRunEnd {active : ℕ → Prop} {size a b c : ℕ}
    (h₁ : ActiveRun active size a c) (h₂ : ActiveRun active size b c) : a = b := by
  rcases activeRun_separated h₁ h₂ with ⟨h, _⟩ | h | h
  · exact h
  · have := h₂.1
    omega
  · have := h₁.1
    omega

private theorem noRunStarting {active : ℕ → Prop} {size first last : ℕ}
    (hInactive : first = size ∨ ¬ active first) (hRun : ActiveRun active size first last) : False := by
  rcases hInactive with he | hn
  · have := hRun.1
    have := hRun.2.1
    omega
  · exact hn (hRun.2.2.1 _ le_rfl hRun.1)

/-- Processing a position with no processed neighbor starts a singleton run. -/
theorem activeRun_activate_begin_iff {active : ℕ → Prop} {size x a b : ℕ}
    (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ¬ active (x - 1)) (hRight : x + 1 = size ∨ ¬ active (x + 1)) :
    ActiveRun (activate active x) size a b ↔ ActiveRun active size a b ∨ (a = x ∧ b = x) := by
  rw [activeRun_activate_iff hxSize hInactive]
  have hLeftNot {l : ℕ} (hRun : ActiveRun active size l (x - 1)) : False :=
    hLeft (hRun.2.2.1 _ hRun.1 le_rfl)
  apply or_congr
  · constructor
    · exact And.left
    · intro hRun
      refine ⟨hRun, ?_, ?_⟩
      · intro he
        exact noRunStarting hRight (he.symm ▸ hRun)
      · intro he
        have heb : b = x - 1 := by omega
        exact hLeftNot (heb ▸ hRun)
  · constructor
    · rintro ⟨_, _, hL, hR⟩
      refine ⟨hL.elim And.left (fun h => (hLeftNot h.2).elim),
        hR.elim And.left (fun h => (noRunStarting hRight h.2).elim)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨le_rfl, le_rfl, Or.inl ⟨rfl, Or.inr hLeft⟩, Or.inl ⟨rfl, hRight⟩⟩

/-- Processing the right neighbor of an open interval extends its end. -/
theorem activeRun_activate_extendRight_iff {active : ℕ → Prop} {size x l a b : ℕ}
    (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ActiveRun active size l (x - 1)) (hRight : x + 1 = size ∨ ¬ active (x + 1)) :
    ActiveRun (activate active x) size a b ↔
      (ActiveRun active size a b ∧ (a, b) ≠ (l, x - 1)) ∨ (a = l ∧ b = x) := by
  rw [activeRun_activate_iff hxSize hInactive]
  have hLeftActive := hLeft.2.2.1 _ hLeft.1 le_rfl
  apply or_congr
  · constructor
    · rintro ⟨hRun, _, hEnd⟩
      refine ⟨hRun, fun he => hEnd ?_⟩
      have := congrArg Prod.snd he
      omega
    · rintro ⟨hRun, hOther⟩
      refine ⟨hRun, fun he => noRunStarting hRight (he.symm ▸ hRun), ?_⟩
      intro he
      have hb : b = x - 1 := by omega
      exact hOther (Prod.ext (sameRunEnd (hb ▸ hRun) hLeft) hb)
  · constructor
    · rintro ⟨_, _, hL, hR⟩
      refine ⟨?_, hR.elim And.left (fun h => (noRunStarting hRight h.2).elim)⟩
      rcases hL with ⟨_, hEmpty⟩ | ⟨_, hRun⟩
      · exact ((hEmpty.resolve_left hx.ne') hLeftActive).elim
      · exact sameRunEnd hRun hLeft
    · rintro ⟨rfl, rfl⟩
      have := hLeft.1
      exact ⟨by omega, le_rfl, Or.inr ⟨by omega, hLeft⟩, Or.inl ⟨rfl, hRight⟩⟩

/-- Processing the left neighbor of an open interval extends its start. -/
theorem activeRun_activate_extendLeft_iff {active : ℕ → Prop} {size x r a b : ℕ}
    (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ¬ active (x - 1)) (hRight : ActiveRun active size (x + 1) r) :
    ActiveRun (activate active x) size a b ↔
      (ActiveRun active size a b ∧ (a, b) ≠ (x + 1, r)) ∨ (a = x ∧ b = r) := by
  rw [activeRun_activate_iff hxSize hInactive]
  have hLeftNot {l : ℕ} (hRun : ActiveRun active size l (x - 1)) : False :=
    hLeft (hRun.2.2.1 _ hRun.1 le_rfl)
  have hRightActive := hRight.2.2.1 _ le_rfl hRight.1
  have hRightInBounds : x + 1 < size := lt_of_le_of_lt hRight.1 hRight.2.1
  apply or_congr
  · constructor
    · rintro ⟨hRun, hStart, _⟩
      exact ⟨hRun, fun he => hStart (congrArg Prod.fst he).symm⟩
    · rintro ⟨hRun, hOther⟩
      refine ⟨hRun, ?_, ?_⟩
      · intro he
        exact hOther (Prod.ext he.symm (sameRunStart (he.symm ▸ hRun) hRight))
      · intro he
        have hb : b = x - 1 := by omega
        exact hLeftNot (hb ▸ hRun)
  · constructor
    · rintro ⟨_, _, hL, hR⟩
      refine ⟨hL.elim And.left (fun h => (hLeftNot h.2).elim), ?_⟩
      rcases hR with ⟨_, hEmpty⟩ | ⟨_, hRun⟩
      · exact ((hEmpty.resolve_left hRightInBounds.ne) hRightActive).elim
      · exact sameRunStart hRun hRight
    · rintro ⟨rfl, rfl⟩
      have := hRight.1
      exact ⟨le_rfl, by omega, Or.inl ⟨rfl, Or.inr hLeft⟩, Or.inr ⟨by omega, hRight⟩⟩

end PEPSProofs.ReadoutBorn.Strip
