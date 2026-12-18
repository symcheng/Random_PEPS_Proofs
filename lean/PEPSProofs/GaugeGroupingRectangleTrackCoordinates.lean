import PEPSProofs.GaugeGroupingStripComposition

/-! Boundary track coordinates under concatenation of any two seven-row rectangles. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}

omit [Fact (2 < L)] in
theorem gaugeStripSideEdge_right_eq_seam (a b n : ℕ) (i : Fin 3) :
    (gaugeStripSideEdge a b n true i : Edge (torusGraph L L)) =
      gaugeRectangleSeamEdge a b n (gateTrackRow i) := by
  simp only [gaugeStripSideEdge, ite_true, gaugeRectangleSeamEdge, Nat.zero_add]

omit [Fact (2 < L)] in
theorem gaugeStripSideEdge_left_eq_seam (a b n m : ℕ) (i : Fin 3) :
    (gaugeStripSideEdge (a + n) b m false i : Edge (torusGraph L L)) =
      gaugeRectangleSeamEdge a b n (gateTrackRow i) := by
  simp only [gaugeStripSideEdge, Bool.false_eq_true, ite_false, gaugeRectangleSeamEdge, Nat.zero_add]

omit [Fact (2 < L)] in
theorem gaugeStripSideEdge_east_append (a b n m : ℕ) (i : Fin 3) :
    (gaugeStripSideEdge a b (n + m) true i : Edge (torusGraph L L)) =
      gaugeStripSideEdge (a + n) b m true i := by
  simp only [gaugeStripSideEdge, ite_true, add_assoc]

omit [Fact (2 < L)] in
theorem gaugeStripSideEdge_west_append (a b n m : ℕ) (i : Fin 3) :
    (gaugeStripSideEdge a b (n + m) false i : Edge (torusGraph L L)) =
      gaugeStripSideEdge a b n false i := rfl

omit [Fact (2 < L)] in
/-- A seam row outside the three active rows is off both strips' six track ends. -/
theorem gaugeRectangleSeam_off_tracks {a b n m : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hx : a + n + m < L) (hy : b + 7 ≤ L)
    (j : Fin 7) (hj : j ∉ Set.range gateTrackRow) :
    (¬ ∃ east i, (gaugeStripSideEdge a b n east i : Edge (torusGraph L L)) = gaugeRectangleSeamEdge a b n j) ∧
    (¬ ∃ east i, (gaugeStripSideEdge (a + n) b m east i : Edge (torusGraph L L)) =
      gaugeRectangleSeamEdge a b n j) := by
  obtain ⟨_, hrow, _, _⟩ := gaugeRectangleSeamEdge_endpoints (L := L) hn (show a + n < L by omega) hy j
  constructor
  · rintro ⟨east, i, he⟩
    obtain ⟨_, hsideRow, _, _⟩ :=
      gaugeStripSideEdge_endpoints (L := L) ha (show a + n < L by omega) hy east i
    have hr := congrArg (fun (e : Edge (torusGraph L L)) ↦ e.1.1.2.val) he
    rw [hsideRow, hrow] at hr
    exact hj ⟨i, Fin.ext (by omega)⟩
  · rintro ⟨east, i, he⟩
    obtain ⟨_, hsideRow, _, _⟩ :=
      gaugeStripSideEdge_endpoints (L := L) (show 0 < a + n by omega) hx hy east i
    have hr := congrArg (fun (e : Edge (torusGraph L L)) ↦ e.1.1.2.val) he
    rw [hsideRow, hrow] at hr
    exact hj ⟨i, Fin.ext (by omega)⟩


omit [Fact (2 < L)] in
/-- A supported boundary of the whole strip and a supported seam induce supported
boundaries of both subrectangles. -/
theorem gaugeRectangleTrack_supported_inherited {a b n m d : ℕ} [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + 7 ≤ L) :
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a + n) b m 7
    ∀ (θ : Boundary (R ∪ S) → Fin d) (_ : gaugeStripSupported a b (n + m) θ)
    (μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d)
    (_ : ∀ j, j ∉ Set.range gateTrackRow → μ (gaugeRectangleSeamEquiv hn hm hx hy j) = 0),
    gaugeStripSupported a b n (finiteGluingBoundary R S R 0 μ θ) ∧
    gaugeStripSupported (a + n) b m (finiteGluingBoundary R S S 0 μ θ) := by
  intro R S θ hθ μ hμ
  let E := gaugeRectangleSeamEquiv (L := L) hn hm hx hy
  constructor
  · intro e he
    refine finiteGluingBoundary_cases μ θ e (fun hh ↦ hθ _ ?_) ?_
    · rintro ⟨east, i, hi⟩
      cases east
      · exact he ⟨false, i, (gaugeStripSideEdge_west_append a b n m i).symm.trans hi⟩
      · exact gaugeStrip_east_not_incident_left ha hm hx hy i
          (hi.symm ▸ isRegionBoundaryEdge_touches R e.property)
    · intro j hj
      have hj' : E.symm j ∉ Set.range gateTrackRow := by
        rintro ⟨i, hi⟩
        apply he
        refine ⟨true, i, (gaugeStripSideEdge_right_eq_seam a b n i).trans ?_⟩
        have heq : E (gateTrackRow i) = j := by rw [hi, E.apply_symm_apply]
        exact (gaugeRectangleSeamEquiv_val hn hm hx hy _).symm.trans
          ((congrArg Subtype.val heq).trans hj.symm)
      simpa only [E, Equiv.apply_symm_apply] using hμ (E.symm j) hj'
  · intro e he
    refine finiteGluingBoundary_cases μ θ e (fun hh ↦ hθ _ ?_) ?_
    · rintro ⟨east, i, hi⟩
      cases east
      · exact gaugeStrip_west_not_incident_right ha hn hx hy i
          (hi.symm ▸ isRegionBoundaryEdge_touches S e.property)
      · exact he ⟨true, i, (gaugeStripSideEdge_east_append a b n m i).symm.trans hi⟩
    · intro j hj
      have hj' : E.symm j ∉ Set.range gateTrackRow := by
        rintro ⟨i, hi⟩
        apply he
        refine ⟨false, i, (gaugeStripSideEdge_left_eq_seam a b n m i).trans ?_⟩
        have heq : E (gateTrackRow i) = j := by rw [hi, E.apply_symm_apply]
        exact (gaugeRectangleSeamEquiv_val hn hm hx hy _).symm.trans
          ((congrArg Subtype.val heq).trans hj.symm)
      simpa only [E, Equiv.apply_symm_apply] using hμ (E.symm j) hj'

omit [Fact (2 < L)] in
/-- At a joining track, both halves read the same seam coordinate. At the two
exterior tracks, they read the labels of the combined rectangle. -/
theorem gaugeRectangleTrack_labels_inherited {a b n m d : ℕ} [NeZero d]
    (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + 7 ≤ L) :
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a + n) b m 7
    ∀ (θ : Boundary (R ∪ S) → Fin d) (μ : RegionJoiningEdge (Γ := torusGraph L L) R S → Fin d)
    (i : Fin 3),
    let left := finiteGluingBoundary R S R 0 μ θ
    let right := finiteGluingBoundary R S S 0 μ θ
    let middle := μ (gaugeRectangleSeamEquiv hn hm hx hy (gateTrackRow i))
    left (gaugeStripTrack ha hn (show a + n < L by omega) hy false i) =
        θ ⟨gaugeStripSideEdge a b (n + m) false i, by
          dsimp [R, S]; rw [gaugeRectangle_union]; exact gaugeStripSideEdge_boundary ha (by omega) (by omega) hy false i⟩ ∧
      left (gaugeStripTrack ha hn (show a + n < L by omega) hy true i) = middle ∧
      right (gaugeStripTrack (show 0 < a + n by omega) hm hx hy false i) = middle ∧
      right (gaugeStripTrack (show 0 < a + n by omega) hm hx hy true i) =
        θ ⟨gaugeStripSideEdge a b (n + m) true i, by
          dsimp [R, S]; rw [gaugeRectangle_union]; exact gaugeStripSideEdge_boundary ha (by omega) (by omega) hy true i⟩ := by
  intro R S θ μ i
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply finiteGluingBoundary_eq_of_external
  · apply finiteGluingBoundary_eq_of_seam
    exact (gaugeStripSideEdge_right_eq_seam a b n i).trans
      (gaugeRectangleSeamEquiv_val hn hm hx hy _).symm
  · apply finiteGluingBoundary_eq_of_seam
    exact (gaugeStripSideEdge_left_eq_seam a b n m i).trans
      (gaugeRectangleSeamEquiv_val hn hm hx hy _).symm
  · have he : IsRegionBoundaryEdge (R ∪ S) (gaugeStripSideEdge (a + n) b m true i) := by
      rw [← gaugeStripSideEdge_east_append a b n m i]
      dsimp [R, S]
      rw [gaugeRectangle_union]
      exact gaugeStripSideEdge_boundary ha (by omega) (by omega) hy true i
    rw [finiteGluingBoundary_eq_of_external μ θ _ he]
    apply congrArg θ
    exact Subtype.ext (gaugeStripSideEdge_east_append a b n m i).symm

end PEPSProofs.GaugeGrouping
