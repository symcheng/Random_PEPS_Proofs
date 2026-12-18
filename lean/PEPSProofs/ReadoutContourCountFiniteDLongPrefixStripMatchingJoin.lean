import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripPairUpdate
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripRunJoin

/-! The strip's join move implements the actual joining of two processed
pieces in the contour, including after cache normalization. -/

namespace PEPSProofs.ReadoutBorn.Strip

def ModelsRuns (active : ℕ → Prop) (size : ℕ) (paths : List (ℕ × ℕ)) : Prop :=
  (State.pending paths).Valid ∧ ∀ p : Sym2 ℕ, p ∈ pathPairs paths ↔
    ∃ a b, ActiveRun active size a b ∧ p = s(a - 1, b)

/-- Normalizing a cache key does not change which runs its pairs record. -/
theorem decodeKey_modelsRuns {active : ℕ → Prop} {size : ℕ} {paths : List (ℕ × ℕ)}
    (h : ModelsRuns active size paths) :
    ∃ normalized, decodeKey (State.pending paths).key = .pending normalized ∧
      ModelsRuns active size normalized := by
  obtain ⟨normalized, hKey, hPerm⟩ := decodeKey_pathPairs paths
  have hValid := decodeKey_valid h.1
  rw [hKey] at hValid
  exact ⟨normalized, hKey, hValid, fun p => hPerm.mem_iff.trans (h.2 p)⟩

/-- A key for processed runs exposes exactly the edges of their frontier. -/
theorem modelsRuns_iff_crossing {active : ℕ → Prop} {size edge : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (he : edge < size) (h : ModelsRuns active size paths) :
    edge ∈ exposed paths ↔ CrossesActive active size edge := by
  rw [mem_exposed_iff_pathPair, crossesActive_iff_runPort hZero he]
  constructor
  · rintro ⟨mate, hPair⟩
    obtain ⟨a, b, hRun, hEq⟩ := (h.2 _).mp hPair
    exact ⟨a, b, hRun, (Sym2.eq_iff.mp hEq).imp And.left And.left⟩
  · rintro ⟨a, b, hRun, he | he⟩
    · exact ⟨b, (h.2 _).mpr ⟨a, b, hRun, by rw [he]⟩⟩
    · exact ⟨a - 1, (h.2 _).mpr ⟨a, b, hRun, by rw [he, Sym2.eq_swap]⟩⟩

private theorem activeRun_start_pos {active : ℕ → Prop} {size a b : ℕ}
    (hZero : ¬ active 0) (h : ActiveRun active size a b) : 0 < a := by
  by_contra hNot
  exact hZero (h.2.2.1 0 (by omega) (Nat.zero_le _))

private theorem runPair_injective {active : ℕ → Prop} {size a b c d : ℕ}
    (hZero : ¬ active 0) (h : ActiveRun active size a b) (h' : ActiveRun active size c d)
    (hPair : s(a - 1, b) = s(c - 1, d)) : (a, b) = (c, d) := by
  have ha := activeRun_start_pos hZero h
  have hc := activeRun_start_pos hZero h'
  have hab := h.1
  have hcd := h'.1
  rcases Sym2.eq_iff.mp hPair with ⟨hAC, hBD⟩ | ⟨hAD, hBC⟩
  · exact Prod.ext (by omega) hBD
  · omega

/-- If both neighbors of the newly processed position already belong to
processed pieces, the join transition preserves the matching interpretation. -/
theorem advance_join_modelsRuns {active : ℕ → Prop} {size x left right : ℕ}
    {paths : List (ℕ × ℕ)} (hZero : ¬ active 0) (hx : 0 < x) (hxSize : x < size)
    (hInactive : ¬ active x) (hLeft : ActiveRun active size left (x - 1))
    (hRight : ActiveRun active size (x + 1) right) (hModel : ModelsRuns active size paths) :
    ∃ out, advance (.pending paths) (.joinPaths (x - 1) x) = some (.pending out) ∧
      ModelsRuns (activate active x) size out := by
  let a := s(x - 1, left - 1)
  let b := s(x, right)
  have hLeftPair : a = s(left - 1, x - 1) := Sym2.eq_swap
  have hRightPair : b = s(x + 1 - 1, right) := by simp [b]
  have ha := (hModel.2 a).mpr ⟨left, x - 1, hLeft, hLeftPair⟩
  have hb := (hModel.2 b).mpr ⟨x + 1, right, hRight, hRightPair⟩
  have hDistinct : b ≠ a := by
    intro he
    have hp := runPair_injective hZero hRight hLeft (hRightPair.symm.trans (he.trans hLeftPair))
    have hp₁ := congrArg Prod.fst hp
    have hle := hLeft.1
    omega
  have hMate : left - 1 ≠ x := by have := hLeft.1; omega
  obtain ⟨rest, hPerm, hAdvance⟩ := advance_join_pathPairs hModel.1 ha hb hDistinct hMate
  refine ⟨(left - 1, right) :: rest, hAdvance, advance_valid hModel.1 hAdvance, ?_⟩
  have hNodup : (a :: b :: pathPairs rest).Nodup := hPerm.nodup_iff.mp (pathPairs_nodup hModel.1)
  have hOld {p : Sym2 ℕ} : p ∈ pathPairs rest ↔ p ∈ pathPairs paths ∧ p ≠ a ∧ p ≠ b := by
    constructor
    · intro hRest
      refine ⟨hPerm.mem_iff.mpr (by simp [hRest]), ?_, ?_⟩
      · intro he
        exact (List.nodup_cons.mp hNodup).1 (List.mem_cons_of_mem _ (he ▸ hRest))
      · intro he
        exact (List.nodup_cons.mp hNodup.of_cons).1 (he ▸ hRest)
    · rintro ⟨hMem, hA, hB⟩
      exact (List.mem_cons.mp ((List.mem_cons.mp (hPerm.mem_iff.mp hMem)).resolve_left hA)).resolve_left hB
  intro p
  rw [show pathPairs ((left - 1, right) :: rest) = s(left - 1, right) :: pathPairs rest from rfl, List.mem_cons]
  constructor
  · rintro (rfl | hRest)
    · exact ⟨left, right, (activeRun_activate_join_iff hx hxSize hInactive hLeft hRight).mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩
    · obtain ⟨hMem, hA, hB⟩ := hOld.mp hRest
      obtain ⟨i, j, hRun, hPair⟩ := (hModel.2 p).mp hMem
      refine ⟨i, j, (activeRun_activate_join_iff hx hxSize hInactive hLeft hRight).mpr (Or.inl ⟨hRun, ?_, ?_⟩), hPair⟩
      · intro he
        rw [Prod.mk.injEq] at he
        exact hA (hPair.trans (by rw [he.1, he.2, hLeftPair]))
      · intro he
        rw [Prod.mk.injEq] at he
        exact hB (hPair.trans (by rw [he.1, he.2, hRightPair]))
  · rintro ⟨i, j, hRun, hPair⟩
    rcases (activeRun_activate_join_iff hx hxSize hInactive hLeft hRight).mp hRun with
      ⟨hOldRun, hL, hR⟩ | ⟨rfl, rfl⟩
    · refine Or.inr (hOld.mpr ⟨(hModel.2 p).mpr ⟨i, j, hOldRun, hPair⟩, ?_, ?_⟩)
      · intro he
        exact hL (runPair_injective hZero hOldRun hLeft (hPair.symm.trans (he.trans hLeftPair)))
      · intro he
        exact hR (runPair_injective hZero hOldRun hRight (hPair.symm.trans (he.trans hRightPair)))
    · exact Or.inl hPair

private theorem leftPort_fresh {active : ℕ → Prop} {size x : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ¬ active (x - 1)) (hModel : ModelsRuns active size paths) : x - 1 ∉ exposed paths := by
  rw [modelsRuns_iff_crossing hZero (by omega) hModel, CrossesActive, show x - 1 + 1 = x by omega]
  simp [hLeft, hInactive]

private theorem rightPort_fresh {active : ℕ → Prop} {size x : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hxSize : x < size) (hInactive : ¬ active x)
    (hRight : x + 1 = size ∨ ¬ active (x + 1)) (hModel : ModelsRuns active size paths) : x ∉ exposed paths := by
  rw [modelsRuns_iff_crossing hZero hxSize hModel, CrossesActive]
  rcases hRight with he | hn
  · simp [hInactive, he]
  · simp [hInactive, hn]

/-- Processing a contour vertex whose neighbors are both unprocessed starts
the path consisting of that vertex. -/
theorem advance_begin_modelsRuns {active : ℕ → Prop} {size x : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ¬ active (x - 1)) (hRight : x + 1 = size ∨ ¬ active (x + 1))
    (hModel : ModelsRuns active size paths) :
    advance (.pending paths) (.beginPath (x - 1) x) = some (.pending ((x - 1, x) :: paths)) ∧
      ModelsRuns (activate active x) size ((x - 1, x) :: paths) := by
  have hAdvance : advance (.pending paths) (.beginPath (x - 1) x) = some (.pending ((x - 1, x) :: paths)) := by
    simp [advance, show x - 1 ≠ x by omega,
      leftPort_fresh hZero hx hxSize hInactive hLeft hModel, rightPort_fresh hZero hxSize hInactive hRight hModel]
  refine ⟨hAdvance, advance_valid hModel.1 hAdvance, ?_⟩
  intro p
  rw [show pathPairs ((x - 1, x) :: paths) = s(x - 1, x) :: pathPairs paths from rfl, List.mem_cons]
  constructor
  · rintro (rfl | hMem)
    · exact ⟨x, x, (activeRun_activate_begin_iff hx hxSize hInactive hLeft hRight).mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩
    · obtain ⟨i, j, hRun, hEq⟩ := (hModel.2 p).mp hMem
      exact ⟨i, j, (activeRun_activate_begin_iff hx hxSize hInactive hLeft hRight).mpr (Or.inl hRun), hEq⟩
  · rintro ⟨i, j, hRun, hPair⟩
    rcases (activeRun_activate_begin_iff hx hxSize hInactive hLeft hRight).mp hRun with hOld | ⟨rfl, rfl⟩
    · exact Or.inr ((hModel.2 p).mpr ⟨i, j, hOld, hPair⟩)
    · exact Or.inl hPair

private theorem advance_extend_modelsRuns {active after : ℕ → Prop} {size i j l r input output mate : ℕ}
    {paths : List (ℕ × ℕ)} (hZero : ¬ active 0) (hModel : ModelsRuns active size paths)
    (hRun : ActiveRun active size i j) (hOld : s(input, mate) = s(i - 1, j))
    (hNew : s(mate, output) = s(l - 1, r)) (hFresh : output ∉ exposed paths)
    (hReplace : ∀ a b, ActiveRun after size a b ↔
      (ActiveRun active size a b ∧ (a, b) ≠ (i, j)) ∨ (a = l ∧ b = r)) :
    ∃ out, advance (.pending paths) (.extendPath input output) = some (.pending out) ∧
      ModelsRuns after size out := by
  have hPair := (hModel.2 _).mpr ⟨i, j, hRun, hOld⟩
  obtain ⟨rest, hPerm, hAdvance⟩ := advance_extend_pathPairs hModel.1 hPair hFresh
  have hNodup := hPerm.nodup_iff.mp (pathPairs_nodup hModel.1)
  have hRest {p : Sym2 ℕ} : p ∈ pathPairs rest ↔ p ∈ pathPairs paths ∧ p ≠ s(input, mate) := by
    constructor
    · intro hp
      exact ⟨hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hp), fun he => (List.nodup_cons.mp hNodup).1 (he ▸ hp)⟩
    · exact fun ⟨hp, he⟩ => (List.mem_cons.mp (hPerm.mem_iff.mp hp)).resolve_left he
  refine ⟨(mate, output) :: rest, hAdvance, advance_valid hModel.1 hAdvance, ?_⟩
  intro p
  rw [show pathPairs ((mate, output) :: rest) = s(mate, output) :: pathPairs rest from rfl, List.mem_cons]
  constructor
  · rintro (rfl | hp)
    · exact ⟨l, r, (hReplace l r).mpr (Or.inr ⟨rfl, rfl⟩), hNew⟩
    · obtain ⟨hp, hne⟩ := hRest.mp hp
      obtain ⟨a, b, hRun', he⟩ := (hModel.2 _).mp hp
      refine ⟨a, b, (hReplace a b).mpr (Or.inl ⟨hRun', ?_⟩), he⟩
      intro hab
      rw [Prod.mk.injEq] at hab
      exact hne (he.trans (by rw [hab.1, hab.2, hOld]))
  · rintro ⟨a, b, hRun', he⟩
    rcases (hReplace a b).mp hRun' with ⟨hBefore, hne⟩ | ⟨rfl, rfl⟩
    · refine Or.inr (hRest.mpr ⟨(hModel.2 _).mpr ⟨a, b, hBefore, he⟩, ?_⟩)
      intro hp
      exact hne (runPair_injective hZero hBefore hRun (he.symm.trans (hp.trans hOld)))
    · exact Or.inl (he.trans hNew.symm)

/-- Processing the right neighbor of a path replaces its right endpoint. -/
theorem advance_extendRight_modelsRuns {active : ℕ → Prop} {size x l : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ActiveRun active size l (x - 1)) (hRight : x + 1 = size ∨ ¬ active (x + 1))
    (hModel : ModelsRuns active size paths) :
    ∃ out, advance (.pending paths) (.extendPath (x - 1) x) = some (.pending out) ∧
      ModelsRuns (activate active x) size out :=
  advance_extend_modelsRuns hZero hModel hLeft Sym2.eq_swap rfl
    (rightPort_fresh hZero hxSize hInactive hRight hModel)
    (fun _ _ => activeRun_activate_extendRight_iff hx hxSize hInactive hLeft hRight)

/-- Processing the left neighbor of a path replaces its left endpoint. -/
theorem advance_extendLeft_modelsRuns {active : ℕ → Prop} {size x r : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hLeft : ¬ active (x - 1)) (hRight : ActiveRun active size (x + 1) r)
    (hModel : ModelsRuns active size paths) :
    ∃ out, advance (.pending paths) (.extendPath x (x - 1)) = some (.pending out) ∧
      ModelsRuns (activate active x) size out :=
  advance_extend_modelsRuns hZero hModel hRight (by simp) Sym2.eq_swap
    (leftPort_fresh hZero hx hxSize hInactive hLeft hModel)
    (fun _ _ => activeRun_activate_extendLeft_iff hx hxSize hInactive hLeft hRight)

/-- At the final vertex only one processed component remains. A join of
its two labeled ports closes it regardless of the cache key orientation. -/
theorem advance_close_modelsRuns {active : ℕ → Prop} {size first second : ℕ}
    {paths : List (ℕ × ℕ)} (hSize : 1 < size)
    (hActive : ∀ i, i < size → (active i ↔ i ≠ 0))
    (hEnds : s(first, second) = s(0, size - 1)) (hModel : ModelsRuns active size paths) :
    advance (.pending paths) (.joinPaths first second) = some .closed := by
  have hRun := (activeRun_before_last hSize hActive).mpr (show (1 : ℕ) = 1 ∧ size - 1 = size - 1 by simp)
  have hPair := (hModel.2 _).mpr ⟨1, size - 1, hRun, hEnds⟩
  obtain ⟨rest, hTake⟩ := takePort_of_pathPair hModel.1 hPair
  have hPerm := takePort_pathPairs hTake
  have hNodup := hPerm.nodup_iff.mp (pathPairs_nodup hModel.1)
  have hRest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons p rest =>
      exfalso
      have hp : s(p.1, p.2) ∈ pathPairs (p :: rest) := List.mem_cons_self
      have hIn := hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hp)
      obtain ⟨a, b, hOld, hEq⟩ := (hModel.2 _).mp hIn
      obtain ⟨rfl, rfl⟩ := (activeRun_before_last hSize hActive).mp hOld
      have he : s(p.1, p.2) = s(first, second) := hEq.trans hEnds.symm
      exact (List.nodup_cons.mp hNodup).1 (List.mem_cons.mpr (Or.inl he.symm))
  subst rest
  simp [advance, hTake]

open Classical in
/-- The move at a nonfinal contour position, using cyclic traversal labels. -/
noncomputable def contourOrderMove (active : ℕ → Prop) (size x : ℕ) : Move :=
  if active (x - 1) then
    if x + 1 < size ∧ active (x + 1) then .joinPaths (x - 1) x else .extendPath (x - 1) x
  else
    if x + 1 < size ∧ active (x + 1) then .extendPath x (x - 1) else .beginPath (x - 1) x

/-- Before the final contour vertex, the move specified by the two
neighbors takes any valid matching into the matching for the next frontier. -/
theorem advance_contourOrderMove_modelsRuns {active : ℕ → Prop} {size x : ℕ} {paths : List (ℕ × ℕ)}
    (hZero : ¬ active 0) (hx : 0 < x) (hxSize : x < size) (hInactive : ¬ active x)
    (hModel : ModelsRuns active size paths) :
    ∃ out, advance (.pending paths) (contourOrderMove active size x) = some (.pending out) ∧
      ModelsRuns (activate active x) size out := by
  have hLeft (hActive : active (x - 1)) : ∃ l, ActiveRun active size l (x - 1) := by
    obtain ⟨⟨l, r⟩, ⟨hRun, hFirst, hLast⟩, _⟩ :=
      existsUnique_activeRun_covering hZero (show x - 1 < size by omega) hActive
    have hr : r = x - 1 := by
      by_contra hne
      exact hInactive (hRun.2.2.1 x (by omega) (by omega))
    exact ⟨l, hr ▸ hRun⟩
  have hRight (hBound : x + 1 < size) (hActive : active (x + 1)) : ∃ r, ActiveRun active size (x + 1) r := by
    obtain ⟨⟨l, r⟩, ⟨hRun, hFirst, hLast⟩, _⟩ := existsUnique_activeRun_covering hZero hBound hActive
    have hl : l = x + 1 := by
      by_contra hne
      exact hInactive (hRun.2.2.1 x (by omega) (by omega))
    exact ⟨r, hl ▸ hRun⟩
  have hNoRight (hR : ¬ (x + 1 < size ∧ active (x + 1))) : x + 1 = size ∨ ¬ active (x + 1) := by
    by_cases he : x + 1 = size
    · exact Or.inl he
    · exact Or.inr fun h => hR ⟨by omega, h⟩
  by_cases hL : active (x - 1) <;> by_cases hR : x + 1 < size ∧ active (x + 1)
  · obtain ⟨l, hl⟩ := hLeft hL
    obtain ⟨r, hr⟩ := hRight hR.1 hR.2
    simpa only [contourOrderMove, ite_eq_left hL, ite_eq_left hR] using
      advance_join_modelsRuns hZero hx hxSize hInactive hl hr hModel
  · obtain ⟨l, hl⟩ := hLeft hL
    simpa only [contourOrderMove, ite_eq_left hL, ite_eq_right hR] using
      advance_extendRight_modelsRuns hZero hx hxSize hInactive hl (hNoRight hR) hModel
  · obtain ⟨r, hr⟩ := hRight hR.1 hR.2
    simpa only [contourOrderMove, ite_eq_right hL, ite_eq_left hR] using
      advance_extendLeft_modelsRuns hZero hx hxSize hInactive hL hr hModel
  · have h := advance_begin_modelsRuns hZero hx hxSize hInactive hL (hNoRight hR) hModel
    exact ⟨_, by simpa only [contourOrderMove, ite_eq_right hL, ite_eq_right hR] using h.1, h.2⟩

end PEPSProofs.ReadoutBorn.Strip
