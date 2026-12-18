import PEPSProofs.GaugeGroupingCorridorAssignment
import PEPSProofs.GaugeGroupingStripBoundary

/-! No off-track internal label can contribute to the corridor contraction. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Corridor (a b w : ℕ) := (torusContiguousRectangle a b w 7 : Finset (TorusVertex L L))
private abbrev Internal (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ Corridor (L := L) a b w ∧ e.val.2 ∈ Corridor (L := L) a b w}
private abbrev Boundary (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Corridor (L := L) a b w) e}
private abbrev Sites (a b w : ℕ) := {v : TorusVertex L L // v ∈ Corridor (L := L) a b w}

private theorem corridorRail_internal_position {a b n : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (k : Fin 3) (t : Fin (n + 2))
    (h : (nativeCorridorRail h₇ (show n + 1 < L by omega) (a : ZMod L) (b : ZMod L) (k,t)).val.1
          ∈ Corridor a b (n + 1) ∧
        (nativeCorridorRail h₇ (show n + 1 < L by omega) (a : ZMod L) (b : ZMod L) (k,t)).val.2
          ∈ Corridor a b (n + 1)) :
    ∃ j : Fin n, nativeCorridorRail h₇ (show n + 1 < L by omega) (a : ZMod L) (b : ZMod L) (k,t) =
      (nativeCorridorInternalBond hx.le hy k j).val := by
  let hw : n + 1 < L := by omega
  have hout (east : Bool) : t ≠ (if east then Fin.last (n + 1) else 0) := by
    intro ht
    rw [ht, nativeCorridorRail_outer h₇ hw ha] at h
    have he := gaugeStripSideEdge_boundary ha (show 0 < n + 1 by omega) hx hy east k
    exact he.elim (fun hh ↦ hh.2 h.2) (fun hh ↦ hh.1 h.1)
  have ht₁ : 0 < t.val := by
    by_contra hh
    exact hout false (Fin.ext (by change t.val = 0; omega))
  have ht₂ : t.val < n + 1 := by
    have hg := t.isLt
    by_contra hh
    exact hout true (Fin.ext (by change t.val = n + 1; omega))
  let j : Fin n := ⟨t.val - 1, by omega⟩
  have ht : t = j.castSucc.succ := by apply Fin.ext; dsimp [j]; omega
  exact ⟨j, (congrArg (fun t ↦ nativeCorridorRail h₇ hw (a : ZMod L) (b : ZMod L) (k,t)) ht).trans
    (nativeCorridorRail_succ h₇ hw a b k j.castSucc)⟩

/-- Every internal horizontal port on one of the three tracks is an actual rail bond. -/
theorem nativeCorridor_port_internal_rail {a b n : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (k : Fin 3) (x : Fin (n + 1)) (i : Fin 4) (hi : i = 1 ∨ i = 3)
    (e : Internal (L := L) a b (n + 1))
    (he : e.val = (torusIncidentLeg ((rectangleWireGridSiteEquiv hx.le hy) (x, gateTrackRow k)).val i).val) :
    ∃ j : Fin n, e = nativeCorridorInternalBond hx.le hy k j := by
  let hw : n + 1 < L := by omega
  have he' : e.val = rectangleWireGridEdge h₇ hw (a : ZMod L) (b : ZMod L)
      (rectangleWireGridPort (x, gateTrackRow k) i) :=
    he.trans (rectangleWireGridEdge_ports h₇ hw (a : ZMod L) (b : ZMod L) (x, gateTrackRow k) i).symm
  rcases hi with rfl | rfl
  · rw [corridorGridRail_output] at he'
    obtain ⟨j,hj⟩ := corridorRail_internal_position ha hx hy h₇ k x.succ
      (he' ▸ e.property)
    exact ⟨j, Subtype.ext (he'.trans hj)⟩
  · rw [corridorGridRail_input] at he'
    obtain ⟨j,hj⟩ := corridorRail_internal_position ha hx hy h₇ k x.castSucc
      (he' ▸ e.property)
    exact ⟨j, Subtype.ext (he'.trans hj)⟩


private theorem nativeCorridor_port_zero_off_rail {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (e : Internal (L := L) a b (n + 1))
    (hoff : ¬ ∃ k : Fin 3, ∃ j : Fin n, e = nativeCorridorInternalBond hx.le hy k j)
    (v : Sites (L := L) a b (n + 1)) (i : Fin 4)
    (he : e.val = (torusIncidentLeg v.val i).val)
    (x : IncidentEdge (torusGraph L L) v.val → Fin d) (σ : Fin p)
    (h : nativeCorridorTensor hx.le hy v.val x σ ≠ 0) :
    x (torusIncidentLeg v.val i) = 0 := by
  let E := rectangleWireGridSiteEquiv hx.le hy
  let z := E.symm v
  have hv : (E z).val = v.val := congrArg Subtype.val (E.apply_symm_apply v)
  have hc : corridorReferenceSiteTensor z (fun j ↦ x (torusIncidentLeg v.val j)) σ ≠ 0 := by
    unfold nativeCorridorTensor at h
    rw [dite_eq_left v.property] at h
    exact h
  have hc := (corridorReferenceSiteTensor_ne_zero_iff _ _ _).mp hc
  have hz (hi : i = 1 ∨ i = 3) : z.2 ∉ Set.range gateTrackRow := by
    rintro ⟨k,hk⟩
    have hsite : (E (z.1, gateTrackRow k)).val = v.val := by
      rw [congrArg (fun t ↦ (z.1, t)) hk]
      exact hv
    have he' := he.trans ((congrArg (fun v ↦ (torusIncidentLeg v i).val) hsite).symm)
    obtain ⟨j, hj⟩ := nativeCorridor_port_internal_rail ha hx hy h₇ k z.1 i hi e he'
    exact hoff ⟨k,j,hj⟩
  fin_cases i
  · exact hc.2.1
  · have hh := hc.2.2.2
    rw [ite_eq_right (hz (Or.inl rfl))] at hh
    exact hh.1
  · exact hc.2.2.1
  · have hh := hc.2.2.2
    rw [ite_eq_right (hz (Or.inr rfl))] at hh
    exact hh.2

/-- A contributing term fixes both endpoint labels of any off-track internal edge to zero. -/
theorem nativeCorridorInternalBond_labels_off_rail {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (η : Internal (L := L) a b (n + 1) → Fin d × Fin d)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (σ : Sites (L := L) a b (n + 1) → Fin p)
    (hη : ∀ v, nativeCorridorTensor hx.le hy v.val
      (regionalEndpointLabel (Corridor a b (n + 1)) η θ v) (σ v) ≠ 0)
    (e : Internal (L := L) a b (n + 1))
    (hoff : ¬ ∃ k : Fin 3, ∃ j : Fin n, e = nativeCorridorInternalBond hx.le hy k j) :
    η e = (0, 0) := by
  let head : Sites (L := L) a b (n + 1) := ⟨e.val.1.2, e.property.2⟩
  let tail : Sites (L := L) a b (n + 1) := ⟨e.val.1.1, e.property.1⟩
  let he : IncidentEdge (torusGraph L L) head.val := ⟨e.val, Or.inr rfl⟩
  let te : IncidentEdge (torusGraph L L) tail.val := ⟨e.val, Or.inl rfl⟩
  obtain ⟨i,hi⟩ := torusIncidentLeg_surjective head.val he
  obtain ⟨j,hj⟩ := torusIncidentLeg_surjective tail.val te
  have hz₁ := nativeCorridor_port_zero_off_rail ha hx hy h₇ e hoff head i
    (congrArg Subtype.val hi).symm _ (σ head) (hη head)
  have hz₂ := nativeCorridor_port_zero_off_rail ha hx hy h₇ e hoff tail j
    (congrArg Subtype.val hj).symm _ (σ tail) (hη tail)
  rw [hi] at hz₁
  rw [hj] at hz₂
  unfold regionalEndpointLabel at hz₁ hz₂
  have hn : he.val.1.1 ≠ head.val := e.val.property.1.ne
  rw [dite_eq_left e.property, ite_eq_right hn] at hz₁
  rw [dite_eq_left e.property, ite_eq_left rfl] at hz₂
  exact Prod.ext hz₁ hz₂

end PEPSProofs.GaugeGrouping
