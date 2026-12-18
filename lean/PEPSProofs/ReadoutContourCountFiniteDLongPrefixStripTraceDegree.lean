import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripGridMoves

/-! The selected incident legs determine one local move. This supplies
the trace choice at each degree-zero or degree-two contour vertex. -/

open scoped List

namespace PEPSProofs.ReadoutBorn.Strip

/-- A pair of ordered input and output lists with total degree zero or
two determines exactly one matching move. -/
theorem existsUnique_move_of_degree (incoming outgoing : List ℕ)
    (h : incoming.length + outgoing.length = 0 ∨ incoming.length + outgoing.length = 2) :
    ∃! move : Move, move.inputs = incoming ∧ move.outputs = outgoing := by
  rcases h with hZero | hTwo
  · have hi : incoming = [] := List.length_eq_zero_iff.mp (by omega)
    have ho : outgoing = [] := List.length_eq_zero_iff.mp (by omega)
    subst incoming
    subst outgoing
    refine ⟨.blank, ⟨rfl, rfl⟩, ?_⟩
    intro move hm
    cases move <;> simp_all [Move.inputs, Move.outputs]
  · have hIncoming : incoming.length = 0 ∨ incoming.length = 1 ∨ incoming.length = 2 := by omega
    rcases hIncoming with hIn | hIn | hIn
    · obtain rfl := List.length_eq_zero_iff.mp hIn
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by omega : outgoing.length = 2)
      refine ⟨.beginPath a b, ⟨rfl, rfl⟩, ?_⟩
      intro move hm
      cases move <;> simp_all [Move.inputs, Move.outputs]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hIn
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : outgoing.length = 1)
      refine ⟨.extendPath a b, ⟨rfl, rfl⟩, ?_⟩
      intro move hm
      cases move <;> simp_all [Move.inputs, Move.outputs]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hIn
      obtain rfl := List.length_eq_zero_iff.mp (by omega : outgoing.length = 0)
      refine ⟨.joinPaths a b, ⟨rfl, rfl⟩, ?_⟩
      intro move hm
      cases move <;> simp_all [Move.inputs, Move.outputs]

/-- The prescribed outgoing edges of a degree-zero or degree-two
vertex determine a unique candidate in the actual grid scan. -/
theorem existsUnique_gridMove_of_degree {width height index : ℕ} {state : State}
    (selected : List ℕ) (hSelected : selected <+ outgoingPorts width height index)
    (hDegree : (incomingPorts width index state).length + selected.length = 0 ∨
      (incomingPorts width index state).length + selected.length = 2) :
    ∃! move : Move, move ∈ gridMoves width height index state ∧ move.outputs = selected := by
  obtain ⟨move, ⟨hInputs, hOutputs⟩, hUnique⟩ :=
    existsUnique_move_of_degree (incomingPorts width index state) selected hDegree
  refine ⟨move, ⟨mem_gridMoves_iff.mpr ⟨hInputs, hOutputs ▸ hSelected⟩, hOutputs⟩, ?_⟩
  intro other hOther
  exact hUnique other ⟨(mem_gridMoves_iff.mp hOther.1).1, hOther.2⟩

end PEPSProofs.ReadoutBorn.Strip
