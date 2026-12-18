import PEPSProofs.GaugeGroupingCorridorContraction

/-! The open corridor has support only on its six exposed track legs. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Corridor (a b w : ℕ) := (torusContiguousRectangle a b w 7 : Finset (TorusVertex L L))
private abbrev Internal (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ Corridor (L := L) a b w ∧ e.val.2 ∈ Corridor (L := L) a b w}
private abbrev Boundary (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Corridor (L := L) a b w) e}
private abbrev Sites (a b w : ℕ) := {v : TorusVertex L L // v ∈ Corridor (L := L) a b w}

omit [Fact (2 < L)] in
private theorem boundary_ne_internal {a b w : ℕ} (e : Boundary (L := L) a b w) :
    ¬ (e.val.1.1 ∈ Corridor a b w ∧ e.val.1.2 ∈ Corridor a b w) :=
  e.property.elim (fun h hi ↦ h.2 hi.2) (fun h hi ↦ h.1 hi.1)

private theorem nativeCorridorRail_boundary_position {a b n : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (e : Boundary (L := L) a b (n + 1)) (k : Fin 3) (t : Fin (n + 2))
    (he : e.val = nativeCorridorRail h₇ (by omega : n + 1 < L) (a : ZMod L) (b : ZMod L) (k,t)) :
    ∃ east i, gaugeStripTrack ha (by omega) hx hy east i = e := by
  let hw : n + 1 < L := by omega
  by_cases h0 : t = 0
  · subst t
    exact ⟨false, k, Subtype.ext ((nativeCorridorRail_outer h₇ hw ha false k).symm.trans he.symm)⟩
  by_cases hlast : t = Fin.last (n + 1)
  · subst t
    exact ⟨true, k, Subtype.ext ((nativeCorridorRail_outer h₇ hw ha true k).symm.trans he.symm)⟩
  have hh₀ : t.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hh₁ : t.val ≠ n + 1 := fun h ↦ hlast (Fin.ext h)
  have ht := t.isLt
  let j : Fin n := ⟨t.val - 1, by omega⟩
  have ht' : t = j.castSucc.succ := Fin.ext (by dsimp [j]; omega)
  have hb : e.val = (nativeCorridorInternalBond hx.le hy k j).val := by
    rw [he, ht']
    exact nativeCorridorRail_succ h₇ hw a b k j.castSucc
  exact (boundary_ne_internal e (hb ▸ (nativeCorridorInternalBond hx.le hy k j).property)).elim

private theorem nativeCorridor_port_zero_off_boundary_track {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (e : Boundary (L := L) a b (n + 1))
    (hoff : ¬ ∃ east i, gaugeStripTrack ha (by omega) hx hy east i = e)
    (v : Sites (L := L) a b (n + 1)) (i : Fin 4)
    (he : e.val = (torusIncidentLeg v.val i).val)
    (x : IncidentEdge (torusGraph L L) v.val → Fin d) (σ : Fin p)
    (h : nativeCorridorTensor hx.le hy v.val x σ ≠ 0) :
    x (torusIncidentLeg v.val i) = 0 := by
  let hw : n + 1 < L := by omega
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
    have he' : e.val = rectangleWireGridEdge h₇ hw (a : ZMod L) (b : ZMod L)
        (rectangleWireGridPort (z.1, gateTrackRow k) i) :=
      ((he.trans ((congrArg (fun v ↦ (torusIncidentLeg v i).val) hsite).symm))).trans
        (rectangleWireGridEdge_ports h₇ hw (a : ZMod L) (b : ZMod L) (z.1, gateTrackRow k) i).symm
    apply hoff
    rcases hi with rfl | rfl
    · rw [corridorGridRail_output] at he'
      exact nativeCorridorRail_boundary_position ha hx hy h₇ e k z.1.succ he'
    · rw [corridorGridRail_input] at he'
      exact nativeCorridorRail_boundary_position ha hx hy h₇ e k z.1.castSucc he'
  fin_cases i
  · exact hc.2.1
  · have hh := hc.2.2.2
    rw [ite_eq_right (hz (Or.inl rfl))] at hh
    exact hh.1
  · exact hc.2.2.1
  · have hh := hc.2.2.2
    rw [ite_eq_right (hz (Or.inr rfl))] at hh
    exact hh.2

/-- Any nonzero open label off the six rail ends eliminates every corridor summand,
independently of the matrices inserted on internal bonds. -/
theorem graphOpenInsertedRegion_nativeCorridor_off_track {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (σ : Sites (L := L) a b (n + 1) → Fin p)
    (K : Internal (L := L) a b (n + 1) → Matrix (Fin d) (Fin d) ℂ)
    (e : Boundary (L := L) a b (n + 1)) (he : θ e ≠ 0)
    (hoff : ¬ ∃ east i, gaugeStripTrack ha (by omega) hx hy east i = e) :
    graphOpenInsertedRegion (Corridor a b (n + 1)) K (nativeCorridorTensor hx.le hy) θ σ = 0 := by
  classical
  let R := Corridor (L := L) a b (n + 1)
  -- Choose the port incident to the specified boundary bond, at its interior endpoint.
  obtain ⟨v,iv,hiv⟩ : ∃ (v : Sites (L := L) a b (n + 1)) (iv : IncidentEdge (torusGraph L L) v.val),
      iv.val = e.val := e.property.elim
    (fun hl ↦ ⟨⟨e.val.1.1, hl.1⟩, ⟨e.val, Or.inl rfl⟩, rfl⟩)
    (fun hr ↦ ⟨⟨e.val.1.2, hr.2⟩, ⟨e.val, Or.inr rfl⟩, rfl⟩)
  obtain ⟨i,hi⟩ := torusIncidentLeg_surjective v.val iv
  unfold graphOpenInsertedRegion
  apply Finset.sum_eq_zero
  intro η _
  have hzero : nativeCorridorTensor hx.le hy v.val (regionalEndpointLabel R η θ v) (σ v) = 0 := by
    by_contra h
    apply he
    have hz := nativeCorridor_port_zero_off_boundary_track ha hx hy h₇ e hoff v i
      (hiv.symm.trans (congrArg Subtype.val hi).symm) _ (σ v) h
    rw [hi] at hz
    unfold regionalEndpointLabel at hz
    rw [dite_eq_right (hiv.symm ▸ boundary_ne_internal e)] at hz
    exact (congrArg θ (Subtype.ext hiv)).symm.trans hz
  rw [Finset.prod_eq_zero (Finset.mem_univ v) hzero, mul_zero]

end PEPSProofs.GaugeGrouping
