import PEPSProofs.ReadoutContourCountFiniteDLongPrefixDP

/-! The transfer changes a matching by deleting its consumed pairs and
adding its new pair. Pair order and orientation do not matter. -/

namespace PEPSProofs.ReadoutBorn.Strip

/-- Unordered endpoint pairs, independent of cache key orientation. -/
def pathPairs (paths : List (ℕ × ℕ)) : List (Sym2 ℕ) :=
  paths.map fun p => s(p.1, p.2)

private theorem pair_endpoint_exposed {a b : ℕ} {paths : List (ℕ × ℕ)}
    (h : s(a, b) ∈ pathPairs paths) : a ∈ exposed paths := by
  induction paths with
  | nil => simp [pathPairs] at h
  | cons p paths ih =>
    obtain ⟨x, y⟩ := p
    simp only [pathPairs, List.map_cons, List.mem_cons, Sym2.eq_iff] at h
    rcases h with (⟨rfl, _⟩ | ⟨rfl, _⟩) | h
    · simp [exposed]
    · simp [exposed]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

/-- An exposed endpoint is the first entry of one of the unordered pairs. -/
theorem mem_exposed_iff_pathPair {a : ℕ} {paths : List (ℕ × ℕ)} :
    a ∈ exposed paths ↔ ∃ b, s(a, b) ∈ pathPairs paths := by
  refine ⟨?_, fun ⟨_, h⟩ => pair_endpoint_exposed h⟩
  induction paths with
  | nil => simp [exposed]
  | cons p paths ih =>
    obtain ⟨x, y⟩ := p
    simp only [exposed, List.mem_cons]
    rintro (rfl | rfl | h)
    · exact ⟨y, List.mem_cons_self⟩
    · exact ⟨x, List.mem_cons.mpr (Or.inl Sym2.eq_swap)⟩
    · obtain ⟨b, hb⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-- A valid frontier lists each unordered pair only once. -/
theorem pathPairs_nodup {paths : List (ℕ × ℕ)} (hValid : (State.pending paths).Valid) :
    (pathPairs paths).Nodup := by
  induction paths with
  | nil => exact List.nodup_nil
  | cons p paths ih =>
    obtain ⟨a, b⟩ := p
    have hPorts : (a :: b :: exposed paths).Nodup := hValid
    refine List.nodup_cons.mpr ⟨?_, ih hPorts.of_cons.of_cons⟩
    exact fun hPair => (List.nodup_cons.mp hPorts).1 (List.mem_cons_of_mem _ (pair_endpoint_exposed hPair))

/-- Successful extraction preserves the unordered list of all other pairs. -/
theorem takePort_pathPairs {a b : ℕ} {paths rest : List (ℕ × ℕ)}
    (h : takePort a paths = some (b, rest)) : (pathPairs paths).Perm (s(a, b) :: pathPairs rest) := by
  induction paths generalizing rest with
  | nil => simp [takePort] at h
  | cons p paths ih =>
    obtain ⟨x, y⟩ := p
    rw [takePort] at h
    split at h
    · rename_i hax
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      subst x
      rfl
    · split at h
      · rename_i hay
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        subst y
        simp [pathPairs, Sym2.eq_swap]
      · cases hTail : takePort a paths with
        | none => simp [hTail] at h
        | some result =>
          obtain ⟨c, tail⟩ := result
          simp only [hTail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ((ih hTail).cons (s(x, y))).trans (List.Perm.swap _ _ _)

/-- In a valid matching the mate of a recorded port is exactly the
partner recorded in its unordered pair. -/
theorem takePort_of_pathPair {a b : ℕ} {paths : List (ℕ × ℕ)}
    (hValid : (State.pending paths).Valid) (hPair : s(a, b) ∈ pathPairs paths) :
    ∃ rest : List (ℕ × ℕ), takePort a paths = some (b, rest) := by
  induction paths with
  | nil => simp [pathPairs] at hPair
  | cons p paths ih =>
    obtain ⟨x, y⟩ := p
    have hPorts : (x :: y :: exposed paths).Nodup := hValid
    have ⟨hx, hyTail⟩ := List.nodup_cons.mp hPorts
    have ⟨hy, hTail⟩ := List.nodup_cons.mp hyTail
    simp only [pathPairs, List.map_cons, List.mem_cons, Sym2.eq_iff] at hPair
    rcases hPair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hPair
    · exact ⟨paths, by simp [takePort]⟩
    · have hne : a ≠ b := fun h => hx (by simp [h])
      exact ⟨paths, by simp [takePort, hne]⟩
    · have hMem := pair_endpoint_exposed hPair
      have hax : a ≠ x := fun he => hx (List.mem_cons_of_mem _ (he ▸ hMem))
      have hay : a ≠ y := fun he => hy (he ▸ hMem)
      obtain ⟨rest, hRest⟩ := ih hTail hPair
      exact ⟨(x, y) :: rest, by simp [takePort, hax, hay, hRest]⟩

/-- Extending a path removes the pair incident to its input and connects
the surviving endpoint to the new output. -/
theorem advance_extend_pathPairs {input output mate : ℕ} {paths : List (ℕ × ℕ)}
    (hValid : (State.pending paths).Valid) (hPair : s(input, mate) ∈ pathPairs paths)
    (hFresh : output ∉ exposed paths) :
    ∃ rest, (pathPairs paths).Perm (s(input, mate) :: pathPairs rest) ∧
      advance (.pending paths) (.extendPath input output) = some (.pending ((mate, output) :: rest)) := by
  obtain ⟨rest, hTake⟩ := takePort_of_pathPair hValid hPair
  exact ⟨rest, takePort_pathPairs hTake, by simp [advance, hFresh, hTake]⟩

/-- Joining two different paths removes the two incident pairs and connects
the surviving ends. The statement allows arbitrary key order and orientation. -/
theorem advance_join_pathPairs {first second left right : ℕ} {paths : List (ℕ × ℕ)}
    (hValid : (State.pending paths).Valid) (hFirst : s(first, left) ∈ pathPairs paths)
    (hSecond : s(second, right) ∈ pathPairs paths)
    (hPair : s(second, right) ≠ s(first, left)) (hLeft : left ≠ second) :
    ∃ rest, (pathPairs paths).Perm (s(first, left) :: s(second, right) :: pathPairs rest) ∧
      advance (.pending paths) (.joinPaths first second) = some (.pending ((left, right) :: rest)) := by
  obtain ⟨remaining, hTake⟩ := takePort_of_pathPair hValid hFirst
  have hPerm := takePort_pathPairs hTake
  have hSecond' := (List.mem_cons.mp (hPerm.mem_iff.mp hSecond)).resolve_left hPair
  have hRemaining : (State.pending remaining).Valid :=
    (((takePort_exposed hTake).nodup_iff.mp hValid).of_cons).of_cons
  obtain ⟨rest, hTake₂⟩ := takePort_of_pathPair hRemaining hSecond'
  refine ⟨rest, hPerm.trans ((takePort_pathPairs hTake₂).cons _), ?_⟩
  simp [advance, hTake, hTake₂, hLeft]

/-- Cache normalization leaves the unordered path matching unchanged. -/
theorem decodeKey_pathPairs (paths : List (ℕ × ℕ)) :
    ∃ pairs, decodeKey (State.pending paths).key = .pending pairs ∧
      (pathPairs pairs).Perm (pathPairs paths) := by
  refine ⟨_, rfl, ?_⟩
  exact key_preserves_pairs paths

end PEPSProofs.ReadoutBorn.Strip
