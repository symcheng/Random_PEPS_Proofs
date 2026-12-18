import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripEdgeAddress

/-! A selected edge leaves the scan frontier exactly at its decoded
later vertex. -/

namespace PEPSProofs.ReadoutBorn.Strip

private theorem mem_outgoingPorts_split {width height index label : ℕ} :
    label ∈ outgoingPorts width height index ↔
      (index % (width + 1) < width ∧ label = 2 * index) ∨
      (index / (width + 1) < height ∧ label = 2 * index + 1) := by
  by_cases hE : index % (width + 1) < width <;> by_cases hN : index / (width + 1) < height <;>
    simp [outgoingPorts, hE, hN]

private theorem mem_incomingPorts_split {width index label : ℕ} {state : State} :
    label ∈ incomingPorts width index state ↔
      ((0 < index % (width + 1) ∧ 2 * (index - 1) ∈ state.ports) ∧ label = 2 * (index - 1)) ∨
      ((0 < index / (width + 1) ∧ 2 * (index - (width + 1)) + 1 ∈ state.ports) ∧
        label = 2 * (index - (width + 1)) + 1) := by
  by_cases hW : 0 < index % (width + 1) ∧ 2 * (index - 1) ∈ state.ports <;>
    by_cases hS : 0 < index / (width + 1) ∧ 2 * (index - (width + 1)) + 1 ∈ state.ports <;>
    simp only [incomingPorts, hW, hS, ite_true, ite_false, List.nil_append, List.append_nil,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false, false_or, true_and, false_and]

/-- An available grid edge is consumed exactly at its later endpoint,
provided it is currently exposed as an open port. -/
theorem mem_incomingPorts_iff_target {width height index label : ℕ} {state : State}
    (hAddress : label ∈ outgoingPorts width height (edgeSource label)) :
    label ∈ incomingPorts width index state ↔ label ∈ state.ports ∧ edgeTarget width label = index := by
  rw [mem_incomingPorts_split]
  constructor
  · rintro (⟨⟨hCol, hPort⟩, rfl⟩ | ⟨⟨hRow, hPort⟩, rfl⟩)
    · have hIndex : 0 < index := hCol.trans_le (Nat.mod_le _ _)
      have hp : (2 * (index - 1)) % 2 = 0 := by omega
      exact ⟨hPort, by simp only [edgeTarget, edgeSource, hp, ite_true]; omega⟩
    · have hIndex := (Nat.div_pos_iff.mp hRow).2
      have hp : (2 * (index - (width + 1)) + 1) % 2 = 1 := by omega
      exact ⟨hPort, by simp only [edgeTarget, edgeSource, hp, Nat.one_ne_zero, ite_false]; omega⟩
  · rintro ⟨hPort, hTarget⟩
    obtain ⟨hCol, he⟩ | ⟨hRow, he⟩ := mem_outgoingPorts_split.mp hAddress
    · have hi : edgeSource label + 1 = index := by
        have hp : label % 2 = 0 := by omega
        simpa only [edgeTarget, hp, ite_true] using hTarget
      have hEq : label = 2 * (index - 1) := by omega
      have hCol' : 0 < index % (width + 1) := by
        have hw : 1 < width + 1 := by omega
        have hBound : edgeSource label % (width + 1) + 1 < width + 1 := by omega
        rw [← hi, Nat.add_mod, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hBound]
        omega
      exact Or.inl ⟨⟨hCol', hEq ▸ hPort⟩, hEq⟩
    · have hi : edgeSource label + (width + 1) = index := by
        have hp : label % 2 = 1 := by omega
        simpa only [edgeTarget, hp, Nat.one_ne_zero, ite_false] using hTarget
      have hEq : label = 2 * (index - (width + 1)) + 1 := by omega
      have hRow' : 0 < index / (width + 1) := Nat.div_pos (by omega) (by omega)
      exact Or.inr ⟨⟨hRow', hEq ▸ hPort⟩, hEq⟩

/-- A real QICLean square-lattice edge has precisely the correct
incoming incidence at its later vertex. -/
theorem gridEdge_mem_incoming_iff {width height index : ℕ} {u v : DualCorner width height}
    {state : State} (h : (ManyBody.squareLatticeGraph (width + 1) (height + 1)).Adj u v) :
    edgeAddress s(u, v) ∈ incomingPorts width index state ↔
      edgeAddress s(u, v) ∈ state.ports ∧ max (vertexIndex u) (vertexIndex v) = index := by
  rw [mem_incomingPorts_iff_target (edgeAddress_mem_outgoing h), (edgeAddress_endpoints h).2]

end PEPSProofs.ReadoutBorn.Strip
