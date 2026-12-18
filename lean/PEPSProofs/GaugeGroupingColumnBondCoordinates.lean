import PEPSProofs.GaugeGroupingBoundaryShellGeometry

/-! Separate every native internal bond into a horizontal interface or a vertical column bond. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Internal bonds of a rectangle with one more site than bonds in each direction. -/
abbrev RectangleInternalBond (k n : ℕ) := (Fin n × Fin (k+1)) ⊕ (Fin (n+1) × Fin k)

/-- Shift each internal horizontal or vertical bond to its coordinate in the full edge grid. -/
def rectangleInternalBondGrid {k n : ℕ} :
    RectangleInternalBond k n ↪ RectangleWireGridEdge (k+1) (n+1) where
  toFun
    | .inl (x,y) => .inl (x.castSucc.succ,y)
    | .inr (x,y) => .inr (x,y.castSucc.succ)
  inj' := by
    rintro (⟨x,y⟩ | ⟨x,y⟩) (⟨x',y'⟩ | ⟨x',y'⟩) h
    · obtain ⟨hx,hy⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact congrArg₂ (fun u v ↦ Sum.inl (u,v))
        (Fin.ext (by have hv := congrArg Fin.val hx; simpa only [Fin.val_succ, Fin.val_castSucc,
          Nat.add_right_cancel_iff] using hv)) hy
    · cases h
    · cases h
    · obtain ⟨hx,hy⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact congrArg₂ (fun u v ↦ Sum.inr (u,v)) hx
        (Fin.ext (by have hv := congrArg Fin.val hy; simpa only [Fin.val_succ, Fin.val_castSucc,
          Nat.add_right_cancel_iff] using hv))

/-- Every grid coordinate is either an internal bond or an explicitly numbered exterior bond. -/
theorem rectangleInternalBondGrid_or_boundary {k n : ℕ} (e : RectangleWireGridEdge (k+1) (n+1)) :
    (∃ u, rectangleInternalBondGrid u = e) ∨
      ∃ u : RectangleBoundaryLeg (k+1) (n+1),
        rectangleBoundaryWireEdge (s := 0) (by omega) (by omega) (u,0) = e := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · by_cases h0 : x.val = 0
    · right
      exact ⟨.inl (false,y), congrArg (fun z ↦ Sum.inl (z,y)) (Fin.ext h0.symm)⟩
    by_cases hlast : x.val = n+1
    · right
      exact ⟨.inl (true,y), congrArg (fun z ↦ Sum.inl (z,y)) (Fin.ext hlast.symm)⟩
    left
    have hx := x.isLt
    refine ⟨.inl (⟨x.val-1,by omega⟩,y), congrArg (fun z ↦ Sum.inl (z,y)) (Fin.ext ?_)⟩
    change x.val - 1 + 1 = x.val
    omega
  · by_cases h0 : y.val = 0
    · right
      exact ⟨.inr (false,x), congrArg (fun z ↦ Sum.inr (x,z)) (Fin.ext h0.symm)⟩
    by_cases hlast : y.val = k+1
    · right
      exact ⟨.inr (true,x), congrArg (fun z ↦ Sum.inr (x,z)) (Fin.ext hlast.symm)⟩
    left
    have hy := y.isLt
    refine ⟨.inr (x,⟨y.val-1,by omega⟩), congrArg (fun z ↦ Sum.inr (x,z)) (Fin.ext ?_)⟩
    change y.val - 1 + 1 = y.val
    omega

/-- The exact native endpoints of a horizontal interface bond. -/
theorem rectangleWireGridEdge_horizontal_internal {a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (x : Fin n) (y : Fin (k+1)) :
    (rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (.inl (x.castSucc.succ,y))).val.1 = ((rectangleWireGridSiteEquiv hx hy) (x.castSucc,y)).val ∧
      (rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (.inl (x.castSucc.succ,y))).val.2 =
        ((rectangleWireGridSiteEquiv hx hy) (x.succ,y)).val := by
  let z := ((rectangleWireGridSiteEquiv hx hy) (x.castSucc,y)).val
  obtain ⟨hxval,_⟩ := rectangleWireGridSite_val hx hy (x.castSucc,y)
  have hlt : z.1.val + 1 < L := by
    change ((rectangleWireGridSite _ _ (a : ZMod L) (b : ZMod L)) (x.castSucc,y)).1.val + 1 < L
    rw [hxval]
    change a + x.val + 1 < L
    have := x.isLt
    omega
  obtain ⟨ht,hh⟩ := torusRightEdge_endpoints_of_lt (p := z) hlt
  have he : rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (.inl (x.castSucc.succ,y)) =
      torusRightEdge z := rectangleWireGridEdge_ports hk hn _ _ (x.castSucc,y) 1
  rw [he, ht, hh]
  refine ⟨rfl, Prod.ext ?_ rfl⟩
  change (a : ZMod L) + ((x.val : ℕ) : ZMod L) + 1 =
    (a : ZMod L) + (((x.val + 1 : ℕ) : ZMod L))
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- The exact native endpoints of a vertical column bond. -/
theorem rectangleWireGridEdge_vertical_internal {a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (x : Fin (n+1)) (y : Fin k) :
    (rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (.inr (x,y.castSucc.succ))).val.1 = ((rectangleWireGridSiteEquiv hx hy) (x,y.castSucc)).val ∧
      (rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (.inr (x,y.castSucc.succ))).val.2 =
        ((rectangleWireGridSiteEquiv hx hy) (x,y.succ)).val := by
  let z := ((rectangleWireGridSiteEquiv hx hy) (x,y.castSucc)).val
  obtain ⟨_,hyval⟩ := rectangleWireGridSite_val hx hy (x,y.castSucc)
  have hlt : z.2.val + 1 < L := by
    change ((rectangleWireGridSite _ _ (a : ZMod L) (b : ZMod L)) (x,y.castSucc)).2.val + 1 < L
    rw [hyval]
    change b + y.val + 1 < L
    have := y.isLt
    omega
  obtain ⟨ht,hh⟩ := torusUpEdge_endpoints_of_lt (p := z) hlt
  have he : rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (.inr (x,y.castSucc.succ)) =
      torusUpEdge z := rectangleWireGridEdge_ports hk hn _ _ (x,y.castSucc) 0
  rw [he, ht, hh]
  refine ⟨rfl, Prod.ext rfl ?_⟩
  change (b : ZMod L) + ((y.val : ℕ) : ZMod L) + 1 =
    (b : ZMod L) + (((y.val + 1 : ℕ) : ZMod L))
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- The native internal edge type equals the disjoint union of horizontal and vertical grid bonds. -/
noncomputable def rectangleInternalBondEquiv {a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L) :
    RectangleInternalBond k n ≃
      {e : Edge (torusGraph L L) // e.val.1 ∈ torusContiguousRectangle a b (n+1) (k+1) ∧
        e.val.2 ∈ torusContiguousRectangle a b (n+1) (k+1)} := by
  let R : Finset (TorusVertex L L) := torusContiguousRectangle a b (n+1) (k+1)
  let E := rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L)
  let F := rectangleWireGridSiteEquiv hx hy
  have hm (q : RectangleInternalBond k n) :
      (E (rectangleInternalBondGrid q)).val.1 ∈ R ∧ (E (rectangleInternalBondGrid q)).val.2 ∈ R := by
    rcases q with ⟨x,y⟩ | ⟨x,y⟩
    · obtain ⟨h₁,h₂⟩ := rectangleWireGridEdge_horizontal_internal hx hy hn hk x y
      exact ⟨h₁.symm ▸ (F (x.castSucc,y)).property, h₂.symm ▸ (F (x.succ,y)).property⟩
    · obtain ⟨h₁,h₂⟩ := rectangleWireGridEdge_vertical_internal hx hy hn hk x y
      exact ⟨h₁.symm ▸ (F (x,y.castSucc)).property, h₂.symm ▸ (F (x,y.succ)).property⟩
  refine Equiv.ofBijective (fun q ↦ ⟨E (rectangleInternalBondGrid q),hm q⟩) ⟨?_,?_⟩
  · intro x y h
    exact rectangleInternalBondGrid.injective (E.injective (congrArg Subtype.val h))
  · intro e
    let v : {v : TorusVertex L L // v ∈ R} := ⟨e.val.1.1,e.property.1⟩
    let ie : IncidentEdge (torusGraph L L) v.val := ⟨e.val, Or.inl rfl⟩
    obtain ⟨i,hi⟩ := torusIncidentLeg_surjective v.val ie
    let g := rectangleWireGridPort (F.symm v) i
    have hport := rectangleWireGridEdge_ports hk hn (a : ZMod L) (b : ZMod L) (F.symm v) i
    have hsite : (rectangleWireGridSite hk.le hn.le (a : ZMod L) (b : ZMod L) (F.symm v)) = v.val :=
      congrArg Subtype.val (F.apply_symm_apply v)
    have hg : E g = e.val := hport.trans ((congrArg (fun v ↦ (torusIncidentLeg v i).val) hsite).trans
      (congrArg Subtype.val hi))
    rcases rectangleInternalBondGrid_or_boundary g with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact ⟨q,Subtype.ext ((congrArg E hq).trans hg)⟩
    · have hb : IsRegionBoundaryEdge R (E g) :=
        (rectangleWireGridEdge_boundary_iff_outer (s := 0) (by omega) (by omega)
          (by omega) (by omega) hx hy hk hn g).mpr ⟨q,hq.symm⟩
      rw [hg] at hb
      exact (hb.elim (fun h ↦ h.2 e.property.2) (fun h ↦ h.1 e.property.1)).elim

/-- Forgetting membership proofs recovers the literal grid edge. -/
theorem rectangleInternalBondEquiv_val {a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (q : RectangleInternalBond k n) :
    (rectangleInternalBondEquiv hx hy hn hk q).val =
      rectangleWireGridEdge hk hn (a : ZMod L) (b : ZMod L) (rectangleInternalBondGrid q) := rfl

end PEPSProofs.GaugeGrouping
