import PEPSProofs.GaugeGroupingBoundaryShellGeometry

/-! Native site tensors and virtual edge assignments of the boundary shell. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- All edges of all boundary paths embedded into the torus. -/
noncomputable def rectangleBoundaryWireAtlas {h w s : ℕ}
    (hfit : h < L) (wfit : w < L) (a b : ZMod L) (hh : 4 * s < h) (hw : 4 * s < w) :
    RectangleBoundaryLeg h w × Fin (2 * s + 1) ↪ Edge (torusGraph L L) :=
  (⟨rectangleBoundaryWireEdge (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega),
    rectangleBoundaryWireEdge_injective hh hw⟩ :
      RectangleBoundaryLeg h w × Fin (2 * s + 1) ↪ RectangleWireGridEdge h w).trans
    (rectangleWireGridEdge hfit wfit a b)

/-- Every path bond touches the native boundary shell. -/
theorem rectangleBoundaryWireAtlas_incident_shell {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s + 1)) :
    IsRegionIncidentEdge (gaugeReferenceShell a b h w s)
      (rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, t)) := by
  let h₀ : 2 * s ≤ h := by omega
  let w₀ : 2 * s ≤ w := by omega
  by_cases hin : t.val < 2 * s
  · let i : Fin (2 * s) := ⟨t.val, hin⟩
    let v₀ := rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireSite h₀ w₀ e i)
    have hv : v₀ ∈ gaugeReferenceShell a b h w s :=
      rectangleBoundaryWireSite_mem_shell hx hy hh hw e i
    have hport := (rectangleBoundaryWireEdge_nativePorts hfit wfit (a : ZMod L) (b : ZMod L) h₀ w₀ e i).1
    have ht : i.castSucc = t := Fin.ext rfl
    rw [ht] at hport
    exact hport ▸ isRegionIncidentEdge_of_regionVertex _ ⟨v₀, hv⟩
      (torusIncidentLeg v₀ (boundaryWireInputPort e))
  · let i : Fin (2 * s) := ⟨2 * s - 1, by omega⟩
    let v₀ := rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireSite h₀ w₀ e i)
    have hv : v₀ ∈ gaugeReferenceShell a b h w s :=
      rectangleBoundaryWireSite_mem_shell hx hy hh hw e i
    have hport := (rectangleBoundaryWireEdge_nativePorts hfit wfit (a : ZMod L) (b : ZMod L) h₀ w₀ e i).2
    have ht : i.succ = t := Fin.ext (by dsimp [i]; have := t.isLt; omega)
    rw [ht] at hport
    exact hport ▸ isRegionIncidentEdge_of_regionVertex _ ⟨v₀, hv⟩
      (torusIncidentLeg v₀ (boundaryWireOutputPort e))

/-- The bond of a boundary path at depth zero is exposed by the shell. -/
theorem rectangleBoundaryWireAtlas_boundary_shell {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) (e : RectangleBoundaryLeg h w) :
    IsRegionBoundaryEdge (gaugeReferenceShell a b h w s)
      (rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, 0)) := by
  have hi := rectangleBoundaryWireAtlas_incident_shell hx hy hfit wfit hh hw hs e 0
  have hb : IsRegionBoundaryEdge (torusContiguousRectangle a b w h)
      (rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, 0)) := by
    change IsRegionBoundaryEdge _ (rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireEdge (by omega : 2 * s ≤ h) (by omega : 2 * s ≤ w) (e, 0)))
    rw [rectangleBoundaryWireEdge_outer _ _ (by omega : 0 < h) (by omega : 0 < w) hx hy]
    exact (nativeRectangleBoundaryLegEquiv a b h w (by omega) (by omega) hx hy wfit hfit e).property
  rcases hi with ht | ht <;> rcases hb with hr | hr
  · exact Or.inl ⟨ht, fun hs' ↦ hr.2 (Finset.mem_sdiff.mp hs').1⟩
  · exact (hr.1 (Finset.mem_sdiff.mp ht).1).elim
  · exact (hr.2 (Finset.mem_sdiff.mp ht).1).elim
  · exact Or.inr ⟨fun hs' ↦ hr.1 (Finset.mem_sdiff.mp hs').1, ht⟩

/-- The reference boundary tensor in the common chart of the packed rectangle. -/
noncomputable def nativeReferenceShellTensor {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (hx : a + w ≤ L) (hy : b + h ≤ L)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) : ℂ :=
  if hv : v ∈ torusContiguousRectangle a b w h then
    nativeBoundaryReferenceSiteTensor hp s ((rectangleWireGridSiteEquiv hx hy).symm ⟨v, hv⟩) v x σ
  else 0

/-- At a chart site the native tensor is the explicit four-port site tensor. -/
theorem nativeReferenceShellTensor_chart {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (hx : a + w ≤ L) (hy : b + h ≤ L) (z : Fin w × Fin h)
    (x : IncidentEdge (torusGraph L L) ((rectangleWireGridSiteEquiv hx hy) z).val → Fin d)
    (σ : Fin p) :
    nativeReferenceShellTensor hp s hx hy ((rectangleWireGridSiteEquiv hx hy) z).val x σ =
      nativeBoundaryReferenceSiteTensor hp s z ((rectangleWireGridSiteEquiv hx hy) z).val x σ := by
  unfold nativeReferenceShellTensor
  rw [dite_eq_left ((rectangleWireGridSiteEquiv hx hy) z).property]
  rw [show (⟨((rectangleWireGridSiteEquiv hx hy) z).val, _⟩ :
      {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h}) =
        (rectangleWireGridSiteEquiv hx hy) z from rfl, Equiv.symm_apply_apply]


/-- The checkerboard phase of an entire boundary path in the local chart. -/
def rectangleBoundaryWireOffset {h w : ℕ} : RectangleBoundaryLeg h w → Fin 2
  | .inl (f, y) => boundaryWireOffset w f y.val 1
  | .inr (f, x) => boundaryWireOffset h f x.val 0

private abbrev ShellSite (a b h w s : ℕ) :=
  {v : TorusVertex L L // v ∈ gaugeReferenceShell a b h w s}
private abbrev ShellIncident (a b h w s : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionIncidentEdge (gaugeReferenceShell a b h w s) e}

/-- The physical site of a path, as a member of the shell. -/
def nativeBoundaryShellPathSite {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hh : 4 * s < h) (hw : 4 * s < w)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) : ShellSite (L := L) a b h w s :=
  ⟨rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega) (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e t),
    rectangleBoundaryWireSite_mem_shell hx hy hh hw e t⟩

/-- The site's exposed or internal incident bond at the specified depth of a boundary path. -/
noncomputable def nativeBoundaryShellPathEdge {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s + 1)) : ShellIncident (L := L) a b h w s :=
  ⟨rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, t),
    rectangleBoundaryWireAtlas_incident_shell hx hy hfit wfit hh hw hs e t⟩

/-- Index the full shell coefficient by an incident label assignment, at a native site. -/
def nativeBoundaryShellIncidentAssignment {a b h w s d : ℕ}
    (η : ShellIncident (L := L) a b h w s → Fin d) (v : ShellSite (L := L) a b h w s) :
    IncidentEdge (torusGraph L L) v.val → Fin d :=
  fun e ↦ η ⟨e.val, isRegionIncidentEdge_of_regionVertex _ v e⟩

/-- A nonzero product of all native shell site entries obeys the local digit constraints
along every entire boundary path, even where the other axis also has a copy constraint. -/
theorem nativeReferenceShellTensor_path_step {a b h w s p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (η : ShellIncident (L := L) a b h w s → Fin d) (σ : ShellSite (L := L) a b h w s → Fin p)
    (hη : ∀ v, nativeReferenceShellTensor hp s hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) (σ v) ≠ 0)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) :
    digitWireStep hp (rectangleBoundaryWireOffset e) t.val (σ (nativeBoundaryShellPathSite hx hy hh hw e t))
      (η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t.castSucc))
      (η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t.succ)) := by
  classical
  let w₀ : 2 * s ≤ w := by omega
  let h₀ : 2 * s ≤ h := by omega
  let z := rectangleBoundaryWireSite h₀ w₀ e t
  let v := nativeBoundaryShellPathSite hx hy hh hw e t
  let x := nativeBoundaryShellIncidentAssignment η v
  let A (i : Fin 4) := x (torusIncidentLeg v.val i)
  have hpairs := rectangleBoundaryWireEdge_nativePorts hfit wfit (a : ZMod L) (b : ZMod L) h₀ w₀ e t
  have hi : A (boundaryWireInputPort e) = η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t.castSucc) :=
    congrArg η (Subtype.ext hpairs.1)
  have ho : A (boundaryWireOutputPort e) = η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t.succ) :=
    congrArg η (Subtype.ext hpairs.2)
  have hcoeff : boundaryReferenceSiteTensor hp s z A (σ v) ≠ 0 := by
    have hc := hη v
    change nativeReferenceShellTensor hp s hx hy ((rectangleWireGridSiteEquiv hx hy) z).val x (σ v) ≠ 0 at hc
    have he := nativeReferenceShellTensor_chart hp s hx hy z x (σ v)
    exact fun hzero ↦ hc (he.trans hzero)
  have hconstraints :
      boundaryWireConstraint hp w z.2.val 1 (boundaryWirePosition s z.1) (σ v) (A 3) (A 1) ∧
      boundaryWireConstraint hp h z.1.val 0 (boundaryWirePosition s z.2) (σ v) (A 2) (A 0) := by
    unfold boundaryReferenceSiteTensor at hcoeff
    dsimp only at hcoeff
    split at hcoeff
    · rename_i h
      exact ⟨h.1, h.2.1⟩
    · exact (hcoeff rfl).elim
  change digitWireStep hp (rectangleBoundaryWireOffset e) t.val (σ v) _ _
  rw [← hi, ← ho]
  rcases e with ⟨far, y⟩ | ⟨far, x'⟩
  · have hc := hconstraints.1
    change boundaryWireConstraint hp w y.val 1
      (boundaryWirePosition s (boundaryWireAxisSite w₀ far t)) (σ v) (A 3) (A 1) at hc
    rw [boundaryWirePosition_axisSite hw] at hc
    cases far <;> exact hc
  · have hc := hconstraints.2
    change boundaryWireConstraint hp h x'.val 0
      (boundaryWirePosition s (boundaryWireAxisSite h₀ far t)) (σ v) (A 2) (A 0) at hc
    rw [boundaryWirePosition_axisSite hh] at hc
    cases far <;> exact hc


/-- Every admissible virtual assignment is forced along each wire by the corresponding
outer boundary label. -/
theorem nativeReferenceShellTensor_path_labels {a b h w s p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (η : ShellIncident (L := L) a b h w s → Fin d) (σ : ShellSite (L := L) a b h w s → Fin p)
    (hη : ∀ v, nativeReferenceShellTensor hp s hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) (σ v) ≠ 0)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s + 1)) :
    η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t) =
      residualLabel d p (checkerboardDigitsBefore (rectangleBoundaryWireOffset e) t.val)
        (η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e 0)) :=
  digitRelay_eq_residual hp (rectangleBoundaryWireOffset e)
    (η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e 0))
    (fun i ↦ η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e i))
    (fun i ↦ σ (nativeBoundaryShellPathSite hx hy hh hw e i)) rfl
    (nativeReferenceShellTensor_path_step hp hx hy hfit wfit hh hw hs η σ hη e) t

/-- On the shell, the local site constraints force the intended physical digits and the
zero residual bond at the inner end of every boundary path. -/
theorem nativeReferenceShellTensor_path_records {a b h w s p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hexact : s = Nat.clog p d)
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (η : ShellIncident (L := L) a b h w s → Fin d) (σ : ShellSite (L := L) a b h w s → Fin p)
    (hη : ∀ v, nativeReferenceShellTensor (by omega) s hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) (σ v) ≠ 0)
    (e : RectangleBoundaryLeg h w) :
    η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e (Fin.last (2 * s))) = 0 ∧
      ∀ i : Fin (Nat.clog p d),
        σ (nativeBoundaryShellPathSite hx hy hh hw e
          (Fin.cast (congrArg (2 * ·) hexact.symm) (digitEmissionIndex (rectangleBoundaryWireOffset e) i))) =
        encodedDigits hp (η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e 0)) i := by
  subst s
  let q (i : Fin (2 * Nat.clog p d + 1)) :=
    η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e i)
  let φ (i : Fin (2 * Nat.clog p d)) := σ (nativeBoundaryShellPathSite hx hy hh hw e i)
  exact ⟨digitRelay_last_eq_zero hp (rectangleBoundaryWireOffset e) (q 0) q φ rfl
      (nativeReferenceShellTensor_path_step (by omega) hx hy hfit wfit hh hw hs η σ hη e),
    fun i ↦ digitRelay_emit_eq_digit hp (rectangleBoundaryWireOffset e) (q 0) q φ rfl
      (nativeReferenceShellTensor_path_step (by omega) hx hy hfit wfit hh hw hs η σ hη e) i⟩

end PEPSProofs.GaugeGrouping
