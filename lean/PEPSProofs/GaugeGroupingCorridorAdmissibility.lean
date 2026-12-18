import PEPSProofs.GaugeGroupingCorridorExpected

/-! The corridor's expected rail labels satisfy all active copy constraints. -/

open TNLean.PEPS ManyBody
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Corridor (a b w : ℕ) := (torusContiguousRectangle a b w 7 : Finset (TorusVertex L L))
private abbrev Boundary (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Corridor (L := L) a b w) e}
private abbrev Sites (a b w : ℕ) := {v : TorusVertex L L // v ∈ Corridor (L := L) a b w}

omit [Fact (2 < L)] in
/-- The first rail site copies its west boundary label. -/
theorem nativeCorridorTrackLabels_zero {a b n d : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n) (i : Fin 3) :
    nativeCorridorTrackLabels ha hx hy θ cut i 0 = θ (gaugeStripTrack ha (by omega) hx hy false i) := by
  unfold nativeCorridorTrackLabels wireCutLabels
  rw [Fin.val_zero, ite_eq_left (Nat.zero_le _)]

omit [Fact (2 < L)] in
/-- The last rail site copies its east boundary label. -/
theorem nativeCorridorTrackLabels_last {a b n d : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n) (i : Fin 3) :
    nativeCorridorTrackLabels ha hx hy θ cut i (Fin.last n) =
      θ (gaugeStripTrack ha (by omega) hx hy true i) := by
  unfold nativeCorridorTrackLabels wireCutLabels
  rw [Fin.val_last, ite_eq_right (Nat.not_le_of_lt (cut i).isLt)]

/-- Along an active track, both native horizontal ports read the expected site value. -/
theorem nativeCorridorExpectedLabels_trackPorts {a b n d : ℕ} [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n)
    (i : Fin 3) (x : Fin (n + 1)) :
    let v := (rectangleWireGridSiteEquiv hx.le hy) (x, gateTrackRow i)
    let η := nativeCorridorExpectedLabels ha hx hy h₇ θ cut
    let read := regionalEndpointLabel (Corridor a b (n + 1)) η θ v
    read (torusIncidentLeg v.val 3) = nativeCorridorTrackLabels ha hx hy θ cut i x ∧
    read (torusIncidentLeg v.val 1) = nativeCorridorTrackLabels ha hx hy θ cut i x := by
  let E := rectangleWireGridSiteEquiv hx.le hy
  let v (j : Fin (n + 1)) := E (j, gateTrackRow i)
  let η := nativeCorridorExpectedLabels ha hx hy h₇ θ cut
  let read (j : Fin (n + 1)) := regionalEndpointLabel (Corridor a b (n + 1)) η θ (v j)
  let q := nativeCorridorTrackLabels ha hx hy θ cut i
  have hends := nativeCorridorBoundaryPort_labels ha hx hy h₇ i η θ
  have htrack (j : Fin n) := nativeCorridorInternalBond_labels hx.le hy h₇ (show n + 1 < L by omega) i j η θ
  change read x (torusIncidentLeg (v x).val 3) = q x ∧ read x (torusIncidentLeg (v x).val 1) = q x
  constructor
  · by_cases h0 : x = 0
    · subst x
      exact hends.1.trans (nativeCorridorTrackLabels_zero ha hx hy θ cut i).symm
    · have hn : x.val ≠ 0 := fun he ↦ h0 (Fin.ext (he.trans (Fin.val_zero (n + 1)).symm))
      have hx' := x.isLt
      let j : Fin n := ⟨x.val - 1, by omega⟩
      have hj : j.succ = x := by apply Fin.ext; dsimp [j]; omega
      rw [← hj]
      refine (htrack j).2.trans ?_
      unfold η
      rw [nativeCorridorExpectedLabels_on_rail]
  · by_cases hn : x = Fin.last n
    · subst x
      exact hends.2.trans (nativeCorridorTrackLabels_last ha hx hy θ cut i).symm
    · have hx' := x.isLt
      have hne : x.val ≠ n := fun he ↦ hn (Fin.ext (he.trans (Fin.val_last n).symm))
      let j : Fin n := ⟨x.val, by omega⟩
      have hj : j.castSucc = x := Fin.ext rfl
      rw [← hj]
      refine (htrack j).1.trans ?_
      unfold η
      rw [nativeCorridorExpectedLabels_on_rail]


private theorem nativeCorridor_port_ne_rail {w : ℕ}
    (h₇ : 7 < L) (hw : w < L) (a b : ZMod L) (z : Fin w × Fin 7) (j : Fin 4)
    (hoff : j = 0 ∨ j = 2 ∨ z.2 ∉ Set.range gateTrackRow) (k : Fin 3) (t : Fin (w + 1)) :
    (torusIncidentLeg (rectangleWireGridSite h₇.le hw.le a b z) j).val ≠
      nativeCorridorRail h₇ hw a b (k,t) := by
  intro h
  rw [← rectangleWireGridEdge_ports h₇ hw] at h
  have he := (rectangleWireGridEdge h₇ hw a b).injective h
  fin_cases j
  · cases he
  · have hf := hoff.resolve_left (by decide : (1 : Fin 4) ≠ 0) |>.resolve_left
      (by decide : (1 : Fin 4) ≠ 2)
    exact hf ⟨k, (congrArg Prod.snd (Sum.inl.inj he)).symm⟩
  · cases he
  · have hf := hoff.resolve_left (by decide : (3 : Fin 4) ≠ 0) |>.resolve_left
      (by decide : (3 : Fin 4) ≠ 2)
    exact hf ⟨k, (congrArg Prod.snd (Sum.inl.inj he)).symm⟩

/-- With only track boundary labels exposed, the expected assignment pins each unused port to zero. -/
theorem nativeCorridorExpectedLabels_offTrackPort {a b n d : ℕ} [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n)
    (hθ : ∀ e, (¬ ∃ east i, gaugeStripTrack ha (by omega) hx hy east i = e) → θ e = 0)
    (z : Fin (n + 1) × Fin 7) (j : Fin 4)
    (hoff : j = 0 ∨ j = 2 ∨ z.2 ∉ Set.range gateTrackRow) :
    let v := (rectangleWireGridSiteEquiv hx.le hy) z
    regionalEndpointLabel (Corridor a b (n + 1)) (nativeCorridorExpectedLabels ha hx hy h₇ θ cut)
      θ v (torusIncidentLeg v.val j) = 0 := by
  classical
  let E := rectangleWireGridSiteEquiv hx.le hy
  let v := E z
  let e := torusIncidentLeg v.val j
  let hw : n + 1 < L := by omega
  have hf (k : Fin 3) (t : Fin (n + 2)) :
      e.val ≠ nativeCorridorRail h₇ hw (a : ZMod L) (b : ZMod L) (k,t) :=
    nativeCorridor_port_ne_rail h₇ hw (a : ZMod L) (b : ZMod L) z j hoff k t
  change regionalEndpointLabel _ _ θ v e = 0
  unfold regionalEndpointLabel
  split
  · next he =>
    have hn : ¬ ∃ i, ∃ j, (⟨e.val, he⟩ :
        {e : Edge (torusGraph L L) // e.val.1 ∈ Corridor a b (n + 1) ∧ e.val.2 ∈ Corridor a b (n + 1)}) =
        nativeCorridorInternalBond hx.le hy i j := by
      rintro ⟨i,j,h⟩
      exact hf i j.castSucc.succ ((congrArg Subtype.val h).trans (nativeCorridorRail_succ h₇ hw a b i j.castSucc).symm)
    rw [nativeCorridorExpectedLabels_off_rail ha hx hy h₇ θ cut _ hn, ite_self]
  · apply hθ
    rintro ⟨east,i,h⟩
    exact hf i (if east then Fin.last (n + 1) else 0) ((congrArg Subtype.val h).symm.trans
      (nativeCorridorRail_outer h₇ hw ha east i).symm)

/-- Every native corridor site evaluates to one on the forced assignment and physical zero. -/
theorem nativeCorridorTensor_expected_eq_one {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n)
    (hθ : ∀ e, (¬ ∃ east i, gaugeStripTrack ha (by omega) hx hy east i = e) → θ e = 0)
    (v : Sites (L := L) a b (n + 1)) :
    nativeCorridorTensor hx.le hy v.val
      (regionalEndpointLabel _ (nativeCorridorExpectedLabels ha hx hy h₇ θ cut) θ v) (0 : Fin p) = 1 := by
  classical
  let E := rectangleWireGridSiteEquiv hx.le hy
  obtain ⟨z, rfl⟩ := E.surjective v
  rw [nativeCorridorTensor_chart]
  let x (j : Fin 4) := regionalEndpointLabel _ (nativeCorridorExpectedLabels ha hx hy h₇ θ cut)
    θ (E z) (torusIncidentLeg (E z).val j)
  have h0 : x 0 = 0 := nativeCorridorExpectedLabels_offTrackPort ha hx hy h₇ θ cut hθ z 0 (Or.inl rfl)
  have h2 : x 2 = 0 := nativeCorridorExpectedLabels_offTrackPort ha hx hy h₇ θ cut hθ z 2 (Or.inr (Or.inl rfl))
  have hh : if z.2 ∈ Set.range gateTrackRow then x 1 = x 3 else x 1 = 0 ∧ x 3 = 0 := by
    by_cases h : z.2 ∈ Set.range gateTrackRow
    · rw [ite_eq_left h]
      obtain ⟨i, hi⟩ := h
      have he : (z.1, gateTrackRow i) = z := Prod.ext rfl hi
      have hports := nativeCorridorExpectedLabels_trackPorts ha hx hy h₇ θ cut i z.1
      rw [he] at hports
      exact hports.2.trans hports.1.symm
    · rw [ite_eq_right h]
      exact ⟨nativeCorridorExpectedLabels_offTrackPort ha hx hy h₇ θ cut hθ z 1 (Or.inr (Or.inr h)),
        nativeCorridorExpectedLabels_offTrackPort ha hx hy h₇ θ cut hθ z 3 (Or.inr (Or.inr h))⟩
  unfold corridorReferenceSiteTensor
  exact ite_eq_left ⟨rfl, h0, h2, hh⟩

end PEPSProofs.GaugeGrouping
