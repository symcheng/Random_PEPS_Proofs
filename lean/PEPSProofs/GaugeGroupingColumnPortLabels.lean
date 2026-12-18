import PEPSProofs.GaugeGroupingColumnBondCoordinates
import PEPSProofs.GaugeGroupingOpenNetwork

/-! Explicit independent interface and column labels read at all four native ports. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Internal (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ R ∧ e.val.2 ∈ R}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

/-- Single-site label tuple from the two neighboring interfaces and two vertical bonds. -/
def rectangularColumnPortLabels {X : Type*} {k n : ℕ}
    (θ : RectangleBoundaryLeg (k+1) (n+1) → X)
    (H : Fin n × Fin (k+1) → X × X) (V : Fin (n+1) × Fin k → X × X)
    (x : Fin (n+1)) (y : Fin (k+1)) : Fin 4 → X :=
  ![Fin.lastCases (θ (.inr (true,x))) (fun j ↦ (V (x,j)).2) y,
    Fin.lastCases (θ (.inl (true,y))) (fun j ↦ (H (j,y)).2) x,
    Fin.cases (θ (.inr (false,x))) (fun j ↦ (V (x,j)).1) y,
    Fin.cases (θ (.inl (false,y))) (fun j ↦ (H (j,y)).1) x]

omit [Fact (2 < L)] in
private theorem regionalEndpointLabel_of_tail {d : ℕ} {R : Region (L := L)}
    (η : Internal R → Fin d × Fin d) (θ : Boundary R → Fin d) (v : Sites R)
    (ie : IncidentEdge (torusGraph L L) v.val) (e : Internal R) (he : ie.val = e.val)
    (hv : e.val.1.1 = v.val) : regionalEndpointLabel R η θ v ie = (η e).2 := by
  unfold regionalEndpointLabel
  rw [dite_eq_left (he.symm ▸ e.property), ite_eq_left (he.symm ▸ hv)]
  exact congrArg (fun e : Internal R ↦ (η e).2) (Subtype.ext he)

omit [Fact (2 < L)] in
private theorem regionalEndpointLabel_of_head {d : ℕ} {R : Region (L := L)}
    (η : Internal R → Fin d × Fin d) (θ : Boundary R → Fin d) (v : Sites R)
    (ie : IncidentEdge (torusGraph L L) v.val) (e : Internal R) (he : ie.val = e.val)
    (hv : e.val.1.2 = v.val) : regionalEndpointLabel R η θ v ie = (η e).1 := by
  have hne : e.val.1.1 ≠ v.val := fun he ↦ e.val.property.1.ne (he.trans hv.symm)
  unfold regionalEndpointLabel
  rw [dite_eq_left (he.symm ▸ e.property), ite_eq_right (he.symm ▸ hne)]
  exact congrArg (fun e : Internal R ↦ (η e).1) (Subtype.ext he)

omit [Fact (2 < L)] in
private theorem regionalEndpointLabel_of_boundary {d : ℕ} {R : Region (L := L)}
    (η : Internal R → Fin d × Fin d) (θ : Boundary R → Fin d) (v : Sites R)
    (ie : IncidentEdge (torusGraph L L) v.val) (e : Boundary R) (he : ie.val = e.val) :
    regionalEndpointLabel R η θ v ie = θ e := by
  have hn : ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) :=
    e.property.elim (fun h hh ↦ h.2 hh.2) (fun h hh ↦ h.1 hh.1)
  unfold regionalEndpointLabel
  rw [dite_eq_right (he.symm ▸ hn)]
  exact congrArg θ (Subtype.ext he)

set_option maxHeartbeats 1500000 in
/-- The native open contraction reads the literal row/column labels at each site. -/
theorem rectangularColumnPortLabels_native {d a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L) :
    let R : Region (L := L) := torusContiguousRectangle a b (n+1) (k+1)
    let F := rectangleWireGridSiteEquiv hx hy
    let I := rectangleInternalBondEquiv hx hy hn hk
    let B := nativeRectangleBoundaryLegEquiv a b (k+1) (n+1) (by omega) (by omega) hx hy hn hk
    ∀ (η : Internal R → Fin d × Fin d) (θ : Boundary R → Fin d)
      (x : Fin (n+1)) (y : Fin (k+1)) (i : Fin 4),
    regionalEndpointLabel R η θ (F (x,y)) (torusIncidentLeg (F (x,y)).val i) =
      rectangularColumnPortLabels (θ ∘ B) (fun e ↦ η (I (.inl e)))
        (fun e ↦ η (I (.inr e))) x y i := by
  intro R F I B η θ x y i
  let G := rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L)
  have hp (x : Fin (n+1)) (y : Fin (k+1)) (i : Fin 4) :
      (torusIncidentLeg (F (x,y)).val i).val = G (rectangleWireGridPort (x,y) i) :=
    (rectangleWireGridEdge_ports hk hn _ _ (x,y) i).symm
  have hb (e : RectangleBoundaryLeg (k+1) (n+1)) :
      G (rectangleBoundaryWireEdge (s := 0) (by omega) (by omega) (e,0)) = (B e).val :=
    rectangleBoundaryWireEdge_outer (s := 0) (by omega) (by omega) (by omega) (by omega) hx hy hk hn e
  fin_cases i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) y
    · conv_rhs => simp [rectangularColumnPortLabels]
      apply regionalEndpointLabel_of_boundary
      exact (hp x (Fin.last k) 0).trans (hb (.inr (true,x)))
    · conv_rhs => simp [rectangularColumnPortLabels]
      exact regionalEndpointLabel_of_tail η θ _ _ _ (hp x j.castSucc 0)
        (rectangleWireGridEdge_vertical_internal hx hy hn hk x j).1
  · refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · conv_rhs => simp [rectangularColumnPortLabels]
      apply regionalEndpointLabel_of_boundary
      exact (hp (Fin.last n) y 1).trans (hb (.inl (true,y)))
    · conv_rhs => simp [rectangularColumnPortLabels]
      exact regionalEndpointLabel_of_tail η θ _ _ _ (hp j.castSucc y 1)
        (rectangleWireGridEdge_horizontal_internal hx hy hn hk j y).1
  · refine Fin.cases ?_ (fun j ↦ ?_) y
    · change _ = θ (B (.inr (false,x)))
      apply regionalEndpointLabel_of_boundary
      exact (hp x 0 2).trans (hb (.inr (false,x)))
    · change _ = (η (I (.inr (x,j)))).1
      exact regionalEndpointLabel_of_head η θ _ _ _ (hp x j.succ 2)
        (rectangleWireGridEdge_vertical_internal hx hy hn hk x j).2
  · refine Fin.cases ?_ (fun j ↦ ?_) x
    · change _ = θ (B (.inl (false,y)))
      apply regionalEndpointLabel_of_boundary
      exact (hp 0 y 3).trans (hb (.inl (false,y)))
    · change _ = (η (I (.inl (j,y)))).1
      exact regionalEndpointLabel_of_head η θ _ _ _ (hp j.succ y 3)
        (rectangleWireGridEdge_horizontal_internal hx hy hn hk j y).2

end PEPSProofs.GaugeGrouping
