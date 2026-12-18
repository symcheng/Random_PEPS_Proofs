import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripContourDegree
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripTraceDegree

/-! A simple lattice contour prescribes one of the enumerated strip
transitions whenever the frontier contains its actual crossing ports. -/

open scoped List

namespace PEPSProofs.ReadoutBorn.Strip

open ManyBody (squareLatticeGraph)

private theorem incoming_mem_ports {width index label : ℕ} {state : State}
    (h : label ∈ incomingPorts width index state) : label ∈ state.ports := by
  rw [incomingPorts] at h
  split at h <;> split at h <;> simp_all
  rcases h with rfl | rfl <;> tauto

private theorem outgoing_mem_source {width height index label : ℕ}
    (h : label ∈ outgoingPorts width height index) : edgeSource label = index := by
  rw [outgoingPorts] at h
  split at h <;> split at h <;> simp only [List.mem_append, List.mem_singleton, List.not_mem_nil,
    false_or, or_false] at h <;> unfold edgeSource <;> omega

private theorem incoming_nodup (width index : ℕ) (state : State) : (incomingPorts width index state).Nodup := by
  unfold incomingPorts
  dsimp only
  split <;> split <;> simp
  omega

private theorem outgoing_nodup (width height index : ℕ) : (outgoingPorts width height index).Nodup := by
  unfold outgoingPorts
  split <;> split <;> simp

private theorem edgeSource_lt_target (width label : ℕ) : edgeSource label < edgeTarget width label := by
  unfold edgeTarget
  split <;> omega

/-- At a correct crossing frontier, the cycle's chosen outgoing edges
are one of the enumerated moves. The move is uniquely determined by
its prescribed outgoing legs. -/
theorem existsUnique_gridMove_of_contour {width height m : ℕ} [NeZero m]
    (hm : 2 < m) {f : Fin m → DualCorner width height} (hf : Function.Injective f)
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1)))
    (v : DualCorner width height) (state : State)
    (hPorts : ∀ label, label ∈ state.ports ↔
      label ∈ (Finset.univ.image (contourPort f)) ∧ edgeSource label < vertexIndex v ∧
        vertexIndex v ≤ edgeTarget width label) :
    ∃! move : Move, move ∈ gridMoves width height (vertexIndex v) state ∧
      move.outputs = (outgoingPorts width height (vertexIndex v)).filter
        (fun label => decide (label ∈ Finset.univ.image (contourPort f))) := by
  let selected := Finset.univ.image (contourPort f)
  let incoming := incomingPorts width (vertexIndex v) state
  let outgoing := outgoingPorts width height (vertexIndex v)
  let picked := outgoing.filter (fun label => decide (label ∈ selected))
  have hAvailable {label : ℕ} (h : label ∈ selected) :
      label ∈ outgoingPorts width height (edgeSource label) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact edgeAddress_mem_outgoing (hAdj j)
  have hIncoming {label : ℕ} : label ∈ incoming ↔ label ∈ selected ∧ edgeTarget width label = vertexIndex v := by
    constructor
    · intro h
      have hSelected := ((hPorts label).mp (incoming_mem_ports h)).1
      exact ⟨hSelected, ((mem_incomingPorts_iff_target (hAvailable hSelected)).mp h).2⟩
    · rintro ⟨hSelected, hTarget⟩
      have hState : label ∈ state.ports := (hPorts label).mpr
        ⟨hSelected, hTarget ▸ edgeSource_lt_target width label, hTarget.ge⟩
      exact (mem_incomingPorts_iff_target (hAvailable hSelected)).mpr ⟨hState, hTarget⟩
  have hPicked {label : ℕ} : label ∈ picked ↔ label ∈ selected ∧ edgeSource label = vertexIndex v := by
    simp only [picked, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun ⟨hOut, hSelected⟩ => ⟨hSelected, outgoing_mem_source hOut⟩
    · rintro ⟨hSelected, hSource⟩
      refine ⟨?_, hSelected⟩
      change label ∈ outgoingPorts width height (vertexIndex v)
      rw [← hSource]
      exact hAvailable hSelected
  have hNodup : (incoming ++ picked).Nodup := by
    refine List.nodup_append.mpr ⟨incoming_nodup _ _ _, (outgoing_nodup _ _ _).filter _, ?_⟩
    intro a ha b hb he
    subst b
    have hTarget := (hIncoming.mp ha).2
    have hSource := (hPicked.mp hb).2
    exact (edgeSource_lt_target width a).ne (hSource.trans hTarget.symm)
  have hPortSet : (incoming ++ picked).toFinset = incidentContourPorts f v := by
    ext label
    simp only [List.mem_toFinset, List.mem_append, hIncoming, hPicked, incidentContourPorts, Finset.mem_filter]
    tauto
  have hDegree := incidentContourPorts_degree hm hf hAdj v
  rw [← hPortSet, List.toFinset_card_of_nodup hNodup, List.length_append] at hDegree
  exact existsUnique_gridMove_of_degree picked List.filter_sublist hDegree

end PEPSProofs.ReadoutBorn.Strip
