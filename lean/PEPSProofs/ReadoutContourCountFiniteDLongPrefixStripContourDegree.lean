import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripContourPorts
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripIncidence

/-! Actual simple contours give degree zero or degree two in the scan,
with the two used ports coming from the preceding and following edges. -/

namespace PEPSProofs.ReadoutBorn.Strip

open ManyBody (squareLatticeGraph)

private theorem contourPort_incident_iff {width height m : ℕ} [NeZero m]
    {f : Fin m → DualCorner width height} (i : Fin m) (v : DualCorner width height)
    (hAdj : (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1))) :
    edgeSource (contourPort f i) = vertexIndex v ∨
      edgeTarget width (contourPort f i) = vertexIndex v ↔ f i = v ∨ f (i + 1) = v := by
  obtain ⟨hSource, hTarget⟩ := edgeAddress_endpoints hAdj
  unfold contourPort
  rw [hSource, hTarget]
  by_cases hOrder : vertexIndex (f i) ≤ vertexIndex (f (i + 1))
  · rw [min_eq_left hOrder, max_eq_right hOrder, vertexIndex_injective.eq_iff,
      vertexIndex_injective.eq_iff]
  · have hReverse := le_of_not_ge hOrder
    rw [min_eq_right hReverse, max_eq_left hReverse, vertexIndex_injective.eq_iff,
      vertexIndex_injective.eq_iff, or_comm]

/-- The selected contour edges that meet vertex `v`. -/
def incidentContourPorts {width height m : ℕ} [NeZero m]
    (f : Fin m → DualCorner width height) (v : DualCorner width height) : Finset ℕ :=
  (Finset.univ.image (contourPort f)).filter fun label =>
    edgeSource label = vertexIndex v ∨ edgeTarget width label = vertexIndex v

/-- At a visited contour vertex, the strip sees exactly its preceding
and following edge labels. -/
theorem incidentContourPorts_at {width height m : ℕ} [NeZero m]
    {f : Fin m → DualCorner width height} (hf : Function.Injective f)
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1)))
    (i : Fin m) :
    incidentContourPorts f (f i) = {contourPort f (i - 1), contourPort f i} := by
  ext label
  simp only [incidentContourPorts, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, hHit⟩
    rcases (contourPort_incident_iff j (f i) (hAdj j)).mp hHit with h | h
    · right
      rw [hf h]
    · left
      have he : j = i - 1 := add_right_cancel ((hf h).trans (sub_add_cancel i 1).symm)
      rw [he]
  · rintro (rfl | rfl)
    · refine ⟨⟨i - 1, rfl⟩, (contourPort_incident_iff _ _ (hAdj (i - 1))).mpr ?_⟩
      exact Or.inr (by rw [sub_add_cancel])
    · exact ⟨⟨i, rfl⟩, (contourPort_incident_iff _ _ (hAdj i)).mpr (Or.inl rfl)⟩

/-- The degree of the original simple contour in the scan's edge
addresses is zero off the contour and two on it. -/
theorem incidentContourPorts_degree {width height m : ℕ} [NeZero m]
    (hm : 2 < m) {f : Fin m → DualCorner width height} (hf : Function.Injective f)
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1)))
    (v : DualCorner width height) :
    (incidentContourPorts f v).card = 0 ∨ (incidentContourPorts f v).card = 2 := by
  by_cases hv : ∃ i, f i = v
  · obtain ⟨i, rfl⟩ := hv
    right
    rw [incidentContourPorts_at hf hAdj]
    apply Finset.card_pair
    intro h
    have he := contourPort_injective hm hf hAdj h
    have hAdd : i + 1 = i := (congrArg (· + 1) he.symm).trans (sub_add_cancel i 1)
    have hOne : (1 : Fin m) = 0 := add_left_cancel (hAdd.trans (add_zero i).symm)
    have hFalse := congrArg Fin.val hOne
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Fin.val_zero] at hFalse
    omega
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro label h
    simp only [incidentContourPorts, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨⟨j, rfl⟩, hHit⟩ := h
    rcases (contourPort_incident_iff j v (hAdj j)).mp hHit with h | h
    · exact hv ⟨j, h⟩
    · exact hv ⟨j + 1, h⟩

end PEPSProofs.ReadoutBorn.Strip
