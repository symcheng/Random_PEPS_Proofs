import PEPSProofs.GaugeGroupingCorridorTensor
import PEPSProofs.GaugeGroupingOpenNetwork
import PEPSProofs.GaugeGroupingStripBoundary

/-! The two endpoint labels of every recorded corridor bond are read at its actual native ports. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Corridor (a b w : ℕ) := (torusContiguousRectangle a b w 7 : Finset (TorusVertex L L))
private abbrev Internal (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ Corridor (L := L) a b w ∧ e.val.2 ∈ Corridor (L := L) a b w}
private abbrev Boundary (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Corridor (L := L) a b w) e}

omit [Fact (2 < L)] in
/-- The exact endpoints of an internal horizontal track bond. -/
theorem nativeCorridorBond_endpoints {a b n : ℕ}
    (hx : a + (n + 1) ≤ L) (hy : b + 7 ≤ L) (i : Fin 3) (j : Fin n) :
    let e := (torusRightEdge ((a + j.val : ℕ), (b + (gateTrackRow i).val : ℕ)) : Edge (torusGraph L L))
    e.val.1 = ((rectangleWireGridSiteEquiv hx hy) (j.castSucc, gateTrackRow i)).val ∧
      e.val.2 = ((rectangleWireGridSiteEquiv hx hy) (j.succ, gateTrackRow i)).val := by
  let z : TorusVertex L L := ((a + j.val : ℕ), (b + (gateTrackRow i).val : ℕ))
  have hz : z.1.val = a + j.val := ZMod.val_natCast_of_lt (by have := j.isLt; omega)
  obtain ⟨ht, hh⟩ := torusRightEdge_endpoints_of_lt (p := z) (by rw [hz]; have := j.isLt; omega)
  change (torusRightEdge z).val.1 = _ ∧ (torusRightEdge z).val.2 = _
  rw [ht, hh]
  change z = ((a : ZMod L) + (j.val : ZMod L), (b : ZMod L) + ((gateTrackRow i).val : ZMod L)) ∧
    (z.1 + 1, z.2) = ((a : ZMod L) + ((j.val + 1 : ℕ) : ZMod L),
      (b : ZMod L) + ((gateTrackRow i).val : ZMod L))
  dsimp [z]
  rw [Nat.cast_add a _, Nat.cast_add b _, Nat.cast_add _ 1, Nat.cast_one, ← add_assoc]
  exact ⟨rfl, rfl⟩

omit [Fact (2 < L)] in
/-- The selected recording bond lies entirely inside the corridor block. -/
def nativeCorridorInternalBond {a b n : ℕ}
    (hx : a + (n + 1) ≤ L) (hy : b + 7 ≤ L) (i : Fin 3) (j : Fin n) :
    Internal (L := L) a b (n + 1) :=
  ⟨torusRightEdge ((a + j.val : ℕ), (b + (gateTrackRow i).val : ℕ)), by
    obtain ⟨h₁,h₂⟩ := nativeCorridorBond_endpoints hx hy i j
    exact ⟨h₁.symm ▸ ((rectangleWireGridSiteEquiv hx hy) (j.castSucc, gateTrackRow i)).property,
      h₂.symm ▸ ((rectangleWireGridSiteEquiv hx hy) (j.succ, gateTrackRow i)).property⟩⟩

/-- On the left vertex the east port reads the tail label, and on the right
vertex the west port reads the head label, even for arbitrary inserted matrices. -/
theorem nativeCorridorInternalBond_labels {a b n d : ℕ}
    (hx : a + (n + 1) ≤ L) (hy : b + 7 ≤ L) (h₇ : 7 < L) (hw : n + 1 < L)
    (i : Fin 3) (j : Fin n)
    (η : Internal (L := L) a b (n + 1) → Fin d × Fin d)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) :
    let R := Corridor (L := L) a b (n + 1)
    let E := rectangleWireGridSiteEquiv hx hy
    let left := E (j.castSucc, gateTrackRow i)
    let right := E (j.succ, gateTrackRow i)
    let bond := nativeCorridorInternalBond hx hy i j
    regionalEndpointLabel R η θ left (torusIncidentLeg left.val 1) = (η bond).2 ∧
      regionalEndpointLabel R η θ right (torusIncidentLeg right.val 3) = (η bond).1 := by
  let E := rectangleWireGridSiteEquiv hx hy
  let left := E (j.castSucc, gateTrackRow i)
  let right := E (j.succ, gateTrackRow i)
  let bond := nativeCorridorInternalBond hx hy i j
  obtain ⟨h₁,h₂⟩ := nativeCorridorBond_endpoints hx hy i j
  have heast : (torusIncidentLeg left.val 1).val = bond.val := by
    change (torusIncidentLeg (rectangleWireGridSite h₇.le hw.le (a : ZMod L) (b : ZMod L)
      (j.castSucc, gateTrackRow i)) 1).val = _
    rw [← rectangleWireGridEdge_ports h₇ hw (a : ZMod L) (b : ZMod L) (j.castSucc, gateTrackRow i) 1,
      corridorGridRail_output]
    exact nativeCorridorRail_succ h₇ hw a b i j.castSucc
  have hwest : (torusIncidentLeg right.val 3).val = bond.val := by
    change (torusIncidentLeg (rectangleWireGridSite h₇.le hw.le (a : ZMod L) (b : ZMod L)
      (j.succ, gateTrackRow i)) 3).val = _
    rw [← rectangleWireGridEdge_ports h₇ hw (a : ZMod L) (b : ZMod L) (j.succ, gateTrackRow i) 3,
      corridorGridRail_input]
    exact nativeCorridorRail_succ h₇ hw a b i j.castSucc
  have hne : bond.val.1.1 ≠ right.val := fun he ↦ bond.val.property.1.ne (he.trans h₂.symm)
  change regionalEndpointLabel _ η θ left (torusIncidentLeg left.val 1) = (η bond).2 ∧
    regionalEndpointLabel _ η θ right (torusIncidentLeg right.val 3) = (η bond).1
  constructor
  · unfold regionalEndpointLabel
    rw [dite_eq_left (heast.symm ▸ bond.property), ite_eq_left (heast.symm ▸ h₁)]
    exact congrArg (fun e : Internal (L := L) a b (n + 1) ↦ (η e).2) (Subtype.ext heast)
  · unfold regionalEndpointLabel
    rw [dite_eq_left (hwest.symm ▸ bond.property), ite_eq_right (hwest.symm ▸ hne)]
    exact congrArg (fun e : Internal (L := L) a b (n + 1) ↦ (η e).1) (Subtype.ext hwest)


/-- The labeled endpoints of the corridor rails are precisely the strip track boundary bonds. -/
theorem nativeCorridorRail_outer {a b w : ℕ} (h₇ : 7 < L) (hw : w < L) (ha : 0 < a)
    (east : Bool) (i : Fin 3) :
    nativeCorridorRail h₇ hw (a : ZMod L) (b : ZMod L)
      (i, if east then Fin.last w else 0) = gaugeStripSideEdge a b w east i := by
  cases east
  · change torusRightEdge ((a : ZMod L) + (((0 : Fin (w + 1)).val : ℕ) : ZMod L) - 1,
      (b : ZMod L) + ((gateTrackRow i).val : ZMod L)) =
      torusRightEdge (((0 + a - 1 : ℕ) : ZMod L), ((b + (gateTrackRow i).val : ℕ) : ZMod L))
    rw [Fin.val_zero, Nat.cast_zero, add_zero, Nat.zero_add, Nat.cast_sub ha, Nat.cast_one, Nat.cast_add]
  · change torusRightEdge ((a : ZMod L) + (((Fin.last w).val : ℕ) : ZMod L) - 1,
      (b : ZMod L) + ((gateTrackRow i).val : ZMod L)) =
      torusRightEdge (((0 + (a + w) - 1 : ℕ) : ZMod L), ((b + (gateTrackRow i).val : ℕ) : ZMod L))
    rw [Fin.val_last, Nat.zero_add, Nat.cast_sub (by omega : 1 ≤ a + w), Nat.cast_one,
      Nat.cast_add, Nat.cast_add]

/-- The first and last corridor vertices read their boundary labels directly. -/
theorem nativeCorridorBoundaryPort_labels {a b n d : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (i : Fin 3)
    (η : Internal (L := L) a b (n + 1) → Fin d × Fin d)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) :
    let R := Corridor (L := L) a b (n + 1)
    let E := rectangleWireGridSiteEquiv hx.le hy
    let left := E (0, gateTrackRow i)
    let right := E (Fin.last n, gateTrackRow i)
    regionalEndpointLabel R η θ left (torusIncidentLeg left.val 3) =
        θ (gaugeStripTrack ha (by omega) hx hy false i) ∧
      regionalEndpointLabel R η θ right (torusIncidentLeg right.val 1) =
        θ (gaugeStripTrack ha (by omega) hx hy true i) := by
  let R := Corridor (L := L) a b (n + 1)
  let E := rectangleWireGridSiteEquiv hx.le hy
  let hw : n + 1 < L := by omega
  let left := E (0, gateTrackRow i)
  let right := E (Fin.last n, gateTrackRow i)
  let west := gaugeStripTrack ha (by omega) hx hy false i
  let east := gaugeStripTrack ha (by omega) hx hy true i
  have heast : (torusIncidentLeg right.val 1).val = east.val := by
    change (torusIncidentLeg (rectangleWireGridSite h₇.le hw.le (a : ZMod L) (b : ZMod L)
      (Fin.last n, gateTrackRow i)) 1).val = _
    rw [← rectangleWireGridEdge_ports h₇ hw, corridorGridRail_output]
    have hs : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    exact (congrArg (fun t ↦ nativeCorridorRail h₇ hw (a : ZMod L) (b : ZMod L) (i,t)) hs).trans
      (nativeCorridorRail_outer h₇ hw ha true i)
  have hwest : (torusIncidentLeg left.val 3).val = west.val := by
    change (torusIncidentLeg (rectangleWireGridSite h₇.le hw.le (a : ZMod L) (b : ZMod L)
      (0, gateTrackRow i)) 3).val = _
    rw [← rectangleWireGridEdge_ports h₇ hw, corridorGridRail_input]
    exact nativeCorridorRail_outer h₇ hw ha false i
  have hin (e : Boundary (L := L) a b (n + 1)) : ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) :=
    e.property.elim (fun h hh ↦ h.2 hh.2) (fun h hh ↦ h.1 hh.1)
  change regionalEndpointLabel _ η θ left (torusIncidentLeg left.val 3) = θ west ∧
    regionalEndpointLabel _ η θ right (torusIncidentLeg right.val 1) = θ east
  constructor
  · unfold regionalEndpointLabel
    rw [dite_eq_right (hwest.symm ▸ hin west)]
    exact congrArg θ (Subtype.ext hwest)
  · unfold regionalEndpointLabel
    rw [dite_eq_right (heast.symm ▸ hin east)]
    exact congrArg θ (Subtype.ext heast)

end PEPSProofs.GaugeGrouping
