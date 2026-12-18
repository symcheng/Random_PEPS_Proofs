import PEPSProofs.GaugeGroupingStripBoundary

/-! A native gate-strip implements the ordered product of its gate matrices. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Joining (R S : Region (L := L)) := RegionJoiningEdge (Γ := torusGraph L L) R S

/-- Boundary data supported on the west and east active tracks of the given strip. -/
def gaugeStripSupported {d : ℕ} [NeZero d] {R : Region (L := L)} (a b n : ℕ)
    (θ : Boundary R → Fin d) : Prop :=
  ∀ e, (¬ ∃ east i, gaugeStripSideEdge a b n east i = e.val) → θ e = 0

/-- An open strip with all physical indices set to zero acts as a matrix on its three tracks. -/
def GaugeStripImplements {p d : ℕ} [NeZero p] [NeZero d] {a b n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hx : a + n < L) (hy : b + 7 ≤ L)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (M : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) : Prop :=
  ∀ (θ : Boundary (torusContiguousRectangle a b n 7) → Fin d),
    gaugeStripSupported a b n θ →
      graphOpenRegionNetwork A (torusContiguousRectangle a b n 7) θ (fun _ ↦ 0) =
        M (θ ∘ gaugeStripTrack ha hn hx hy true) (θ ∘ gaugeStripTrack ha hn hx hy false)

omit [Fact (2 < L)] in
private theorem graphOpenRegionNetwork_transport_region {p d : ℕ} [NeZero p]
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    {R S : Region (L := L)} (h : R = S) (θ : Boundary S → Fin d) :
    graphOpenRegionNetwork A R (fun e ↦ θ ⟨e.val, h ▸ e.property⟩) (fun _ ↦ 0) =
      graphOpenRegionNetwork A S θ (fun _ ↦ 0) := by
  cases h
  rfl

theorem gaugeStripImplements_tile {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b : ℕ} (ha : 0 < a) (hx : a + 6 < L) (hy : b + 7 ≤ L)
    (upper : Bool) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    GaugeStripImplements ha (by decide) hx hy
      (nativeGateTileTensor (p := p) hL (a : ZMod L) (b : ZMod L) upper G)
      (gateTileTrackMatrix upper G) := by
  intro θ hθ
  have hR := gateTileTorusRegion_eq_rectangle hL hx.le hy
  let ρ : Boundary (gateTileTorusRegion hL (a : ZMod L) (b : ZMod L)) → Fin d :=
    fun e ↦ θ ⟨e.val, hR ▸ e.property⟩
  have hr : ∀ e, (¬ ∃ east i, nativeGateTileTrack hL (a : ZMod L) (b : ZMod L) east i = e) →
      ρ e = 0 := by
    intro e he
    apply hθ
    rintro ⟨east, i, hi⟩
    exact he ⟨east, i, Subtype.ext ((nativeGateTileTrack_val_eq_strip hL ha east i).trans hi)⟩
  have hread (east : Bool) :
      ρ ∘ nativeGateTileTrack hL (a : ZMod L) (b : ZMod L) east =
        θ ∘ gaugeStripTrack ha (by decide) hx hy east := by
    funext i
    apply congrArg θ
    exact Subtype.ext (nativeGateTileTrack_val_eq_strip hL ha east i)
  have h := nativeGateTile_openRegion_tracks (p := p) hL (a : ZMod L) (b : ZMod L) upper G ρ hr
  rw [hread, hread] at h
  rw [graphOpenRegionNetwork_transport_region _ hR θ] at h
  exact h

omit [Fact (2 < L)] in
/-- An external bond keeps the specified boundary label. -/
theorem finiteGluingBoundary_eq_of_external {d : ℕ} [NeZero d]
    {R S T : Region (L := L)} (η : Joining R S → Fin d) (θ : Boundary (R ∪ S) → Fin d)
    (e : Boundary T) (he : IsRegionBoundaryEdge (R ∪ S) e.val) :
    finiteGluingBoundary R S T 0 η θ e = θ ⟨e.val, he⟩ := by
  classical
  have hn : ¬ ((e.val.1.1 ∈ R ∪ S ∧ e.val.1.2 ∈ R ∪ S) ∧
      ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) ∧ ¬ (e.val.1.1 ∈ S ∧ e.val.1.2 ∈ S)) := by
    rcases he with hh | hh
    · exact fun h ↦ hh.2 h.1.2
    · exact fun h ↦ hh.1 h.1.1
  unfold finiteGluingBoundary
  rw [dite_eq_right hn, dite_eq_left he]

omit [Fact (2 < L)] in
/-- A joining bond takes its label from the seam assignment. -/
theorem finiteGluingBoundary_eq_of_seam {d : ℕ} [NeZero d]
    {R S T : Region (L := L)} (η : Joining R S → Fin d) (θ : Boundary (R ∪ S) → Fin d)
    (e : Boundary T) (j : Joining R S) (he : e.val = j.val) :
    finiteGluingBoundary R S T 0 η θ e = η j := by
  classical
  unfold finiteGluingBoundary
  split
  · exact congrArg η (Subtype.ext he)
  · exact False.elim (‹¬ _› (he ▸ j.property))

omit [Fact (2 < L)] in
/-- A bond has label zero when both possible input assignments give zero. -/
theorem finiteGluingBoundary_cases {d : ℕ} [NeZero d]
    {R S T : Region (L := L)} (η : Joining R S → Fin d) (θ : Boundary (R ∪ S) → Fin d)
    (e : Boundary T) (hθ : ∀ he, θ ⟨e.val, he⟩ = 0)
    (hη : ∀ j : Joining R S, e.val = j.val → η j = 0) :
    finiteGluingBoundary R S T 0 η θ e = 0 := by
  classical
  unfold finiteGluingBoundary
  split
  · exact hη _ rfl
  · split
    · exact hθ _
    · rfl

omit [Fact (2 < L)] in
private theorem joiningEdge_equiv_transport_val {R S T : Region (L := L)}
    (h : T = S) (E : Fin 7 ≃ Joining R T) (j : Fin 7) :
    ((h ▸ E : Fin 7 ≃ Joining R S) j).val = (E j).val := by
  cases h
  rfl

/-- Appending a tile on the right multiplies the strip matrix on the left by the gate. -/
theorem gaugeStripImplements_append {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b n : ℕ} (ha : 0 < a) (hn : 0 < n) (hx : a + n + 6 < L) (hy : b + 7 ≤ L)
    (upper : Bool) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (M : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ)
    (hA : ∀ v ∈ torusContiguousRectangle (a + n) b 6 7,
      A v = nativeGateTileTensor hL ((a + n : ℕ) : ZMod L) (b : ZMod L) upper G v)
    (hM : GaugeStripImplements ha hn (show a + n < L by omega) hy A M) :
    GaugeStripImplements ha (show 0 < n + 6 by omega) (show a + (n + 6) < L by omega) hy A
      (gateTileTrackMatrix upper G * M) := by
  classical
  intro θ hθ
  let R : Region (L := L) := torusContiguousRectangle a b n 7
  let S := gateTileTorusRegion hL ((a + n : ℕ) : ZMod L) (b : ZMod L)
  let H : Region (L := L) := torusContiguousRectangle a b (n + 6) 7
  have hS : S = torusContiguousRectangle (a + n) b 6 7 := gateTileTorusRegion_eq_rectangle hL hx.le hy
  have hH : R ∪ S = H := hS.symm ▸ gaugeRectangle_union a b n 6 7
  have hd : Disjoint R S := hS.symm ▸ gaugeRectangle_disjoint
  let E : Fin 7 ≃ Joining R S := hS.symm ▸ gaugeRectangleSeamEquiv hn (by decide : 0 < 6) hx hy
  have hE (j : Fin 7) : (E j).val = gaugeRectangleSeamEdge a b n j := by
    exact (joiningEdge_equiv_transport_val hS.symm _ j).trans
      (gaugeRectangleSeamEquiv_val hn (by decide : 0 < 6) hx hy j)
  have hE' (j : Fin 7) : (E j).val =
      gateTileTorusEdge hL ((a + n : ℕ) : ZMod L) (b : ZMod L) (.inl (0, j)) :=
    (hE j).trans (gateTileTorusEdge_west_seam hL (a := a) (b := b) hn j).symm
  have hleft (i : Fin 3) :
      gaugeStripSideEdge a b (n + 6) false i = (gaugeStripSideEdge a b n false i : Edge (torusGraph L L)) := rfl
  have hright (i : Fin 3) :
      gaugeStripSideEdge a b (n + 6) true i = (gaugeStripSideEdge (a + n) b 6 true i : Edge (torusGraph L L)) := by
    simp only [gaugeStripSideEdge, ite_true, add_assoc]
  have hmiddle (i : Fin 3) :
      (E (gateTrackRow i)).val = gaugeStripSideEdge a b n true i := by
    rw [hE]
    simp only [gaugeStripSideEdge, ite_true, gaugeRectangleSeamEdge, Nat.zero_add]
  let θ' : Boundary (R ∪ S) → Fin d := fun e ↦ θ ⟨e.val, by
    change IsRegionBoundaryEdge H e.val
    rw [← hH]
    exact e.property⟩
  have hθS (e : Boundary S)
      (h : ¬ ∃ east i, (nativeGateTileTrack hL ((a + n : ℕ) : ZMod L) (b : ZMod L) east i).val = e.val) :
      finiteGluingBoundary R S S 0 (fun _ ↦ 0) θ' e = 0 := by
    refine finiteGluingBoundary_cases _ _ e (fun he ↦ hθ _ ?_) (fun _ _ ↦ rfl)
    rintro ⟨east, i, hi⟩
    cases east
    · exact gaugeStrip_west_not_incident_right ha hn hx hy i
        (hi.symm ▸ isRegionBoundaryEdge_touches _ (hS ▸ e.property))
    · exact h ⟨true, i, (nativeGateTileTrack_val_eq_strip hL (by omega) true i).trans
        ((hright i).symm.trans hi)⟩
  let y := θ ∘ gaugeStripTrack ha (by omega : 0 < n + 6) (show a + (n + 6) < L by omega) hy true
  let x := θ ∘ gaugeStripTrack ha (by omega : 0 < n + 6) (show a + (n + 6) < L by omega) hy false
  have hhull : graphOpenRegionNetwork A H θ (fun _ ↦ 0) =
      graphOpenRegionNetwork A (R ∪ S) θ' (fun _ ↦ 0) :=
    (graphOpenRegionNetwork_transport_region A hH θ).symm
  change graphOpenRegionNetwork A H θ (fun _ ↦ 0) = (gateTileTrackMatrix upper G * M) y x
  rw [hhull, graphOpenRegionNetwork_append_gateTile hL _ _ upper G A R S rfl hd E hE'
    (fun v hv ↦ hA v (hS ▸ hv)) θ' hθS, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let μ := fillGateTrackRow z ∘ E.symm
  let ρ := finiteGluingBoundary R S R 0 μ θ'
  have hs : gaugeStripSupported a b n ρ := by
    intro e he
    refine finiteGluingBoundary_cases _ _ e (fun hh ↦ hθ _ ?_) ?_
    · rintro ⟨east, i, hi⟩
      cases east
      · exact he ⟨false, i, (hleft i).symm.trans hi⟩
      · exact gaugeStrip_east_not_incident_left ha (by decide : 0 < 6) hx hy i
          (hi.symm ▸ isRegionBoundaryEdge_touches _ e.property)
    · intro j hj
      refine fillGateTrackRow_offTrack z (E.symm j) ?_
      rintro ⟨i, hi⟩
      apply he
      have hk : E (gateTrackRow i) = j := by rw [hi, E.apply_symm_apply]
      exact ⟨true, i, (hmiddle i).symm.trans ((congrArg Subtype.val hk).trans hj.symm)⟩
  have hxin : ρ ∘ gaugeStripTrack ha hn (show a + n < L by omega) hy false = x := by
    funext i
    have he : IsRegionBoundaryEdge (R ∪ S)
        (gaugeStripTrack ha hn (show a + n < L by omega) hy false i).val := by
      rw [hH]
      change IsRegionBoundaryEdge H (gaugeStripSideEdge a b n false i)
      rw [← hleft i]
      exact (gaugeStripTrack ha (by omega : 0 < n + 6)
        (show a + (n + 6) < L by omega) hy false i).property
    change ρ _ = _
    unfold ρ
    rw [finiteGluingBoundary_eq_of_external μ θ' _ he]
    apply congrArg θ
    exact Subtype.ext (hleft i).symm
  have hzout : ρ ∘ gaugeStripTrack ha hn (show a + n < L by omega) hy true = z := by
    funext i
    change ρ _ = _
    unfold ρ
    rw [finiteGluingBoundary_eq_of_seam μ θ' _ (E (gateTrackRow i)) (hmiddle i).symm]
    change fillGateTrackRow z (E.symm (E (gateTrackRow i))) = z i
    rw [E.symm_apply_apply, fillGateTrackRow_gateTrackRow]
  have hyout : (fun i ↦ finiteGluingBoundary R S S 0 (fun _ ↦ 0) θ'
        (nativeGateTileTrack hL ((a + n : ℕ) : ZMod L) (b : ZMod L) true i)) = y := by
    funext i
    have hi := nativeGateTileTrack_val_eq_strip hL (show 0 < a + n by omega) (b := b) true i
    have he : IsRegionBoundaryEdge (R ∪ S)
        (nativeGateTileTrack hL ((a + n : ℕ) : ZMod L) (b : ZMod L) true i).val := by
      rw [hH, hi, ← hright]
      exact (gaugeStripTrack ha (by omega : 0 < n + 6)
        (show a + (n + 6) < L by omega) hy true i).property
    rw [finiteGluingBoundary_eq_of_external _ θ' _ he]
    apply congrArg θ
    exact Subtype.ext (hi.trans (hright i).symm)
  change graphOpenRegionNetwork A R ρ (fun _ ↦ 0) *
    gateTileTrackMatrix upper G _ z = gateTileTrackMatrix upper G y z * M z x
  rw [hM ρ hs, hxin, hzout, hyout, mul_comm]

end PEPSProofs.GaugeGrouping
