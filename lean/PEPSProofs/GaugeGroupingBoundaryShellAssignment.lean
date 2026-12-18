import PEPSProofs.GaugeGroupingBoundaryShellRelay

/-! The shell's virtual labels away from its routed wires are fixed to zero. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev ShellSite (a b h w s : ℕ) :=
  {v : TorusVertex L L // v ∈ gaugeReferenceShell a b h w s}
private abbrev ShellIncident (a b h w s : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionIncidentEdge (gaugeReferenceShell a b h w s) e}

/-- The boundary paths form an embedded family of the shell's incident edges. -/
noncomputable def nativeBoundaryShellIncidentAtlas {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) :
    RectangleBoundaryLeg h w × Fin (2 * s + 1) ↪ ShellIncident (L := L) a b h w s :=
  ⟨fun r ↦ nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs r.1 r.2,
    fun _ _ he ↦ (rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw).injective
      (congrArg Subtype.val he)⟩

/-- The expected entire shell assignment extends the wired residual labels by zero.
It includes both the exposed and terminal edges of every path. -/
noncomputable def nativeBoundaryShellExpectedLabels {a b h w s p d : ℕ} [NeZero d]
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) (χ : RectangleBoundaryLeg h w → Fin d) :
    ShellIncident (L := L) a b h w s → Fin d :=
  Function.extend (nativeBoundaryShellIncidentAtlas hx hy hfit wfit hh hw hs)
    (fun r ↦ residualLabel d p (checkerboardDigitsBefore (rectangleBoundaryWireOffset r.1) r.2.val) (χ r.1))
    (fun _ ↦ 0)

theorem nativeBoundaryShellExpectedLabels_on_path {a b h w s p d : ℕ} [NeZero d]
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) (χ : RectangleBoundaryLeg h w → Fin d)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s + 1)) :
    nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
      (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t) =
      residualLabel d p (checkerboardDigitsBefore (rectangleBoundaryWireOffset e) t.val) (χ e) :=
  (nativeBoundaryShellIncidentAtlas hx hy hfit wfit hh hw hs).injective.extend_apply _ _ (e, t)

theorem nativeBoundaryShellExpectedLabels_off_path {a b h w s p d : ℕ} [NeZero d]
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) (χ : RectangleBoundaryLeg h w → Fin d)
    (e : ShellIncident (L := L) a b h w s)
    (he : e ∉ Set.range (nativeBoundaryShellIncidentAtlas hx hy hfit wfit hh hw hs)) :
    nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ e = 0 :=
  Function.extend_apply' _ _ e he

/-- At a nonzero shell tensor a port off the routed wire family must be zero. -/
theorem nativeReferenceShellTensor_port_zero_off_path {a b h w s p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (η : ShellIncident (L := L) a b h w s → Fin d)
    (v : ShellSite (L := L) a b h w s) (φ : Fin p)
    (hη : nativeReferenceShellTensor hp s hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) φ ≠ 0)
    (i : Fin 4) (hi :
      (⟨(torusIncidentLeg v.val i).val, isRegionIncidentEdge_of_regionVertex _ v (torusIncidentLeg v.val i)⟩ :
        ShellIncident (L := L) a b h w s) ∉ Set.range (nativeBoundaryShellIncidentAtlas hx hy hfit wfit hh hw hs)) :
    nativeBoundaryShellIncidentAssignment η v (torusIncidentLeg v.val i) = 0 := by
  classical
  let E := rectangleWireGridSiteEquiv hx hy
  let z := E.symm ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
  have hv : (E z).val = v.val := congrArg Subtype.val (E.apply_symm_apply _)
  let R (j : Fin 4) := nativeBoundaryShellIncidentAssignment η v (torusIncidentLeg v.val j)
  have hlookup (e : RectangleBoundaryLeg h w) (t : Fin (2 * s))
      (hz : rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e t = z)
      (hp' : i = boundaryWireInputPort e ∨ i = boundaryWireOutputPort e) : False := by
    apply hi
    have hpairs := rectangleBoundaryWireEdge_nativePorts hfit wfit (a : ZMod L) (b : ZMod L)
      (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e t
    have hsite : rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e t) = v.val := by
      rw [hz]
      exact hv
    rcases hp' with h | h
    · refine ⟨(e, t.castSucc), Subtype.ext ?_⟩
      exact hpairs.1.symm.trans (congrArg₂ (fun v i ↦ (torusIncidentLeg v i).val) hsite h.symm)
    · refine ⟨(e, t.succ), Subtype.ext ?_⟩
      exact hpairs.2.symm.trans (congrArg₂ (fun v i ↦ (torusIncidentLeg v i).val) hsite h.symm)
  have hH (hh' : i = 1 ∨ i = 3) : boundaryWirePosition s z.1 = none := by
    cases h' : boundaryWirePosition s z.1 with
    | none => rfl
    | some pos =>
      obtain ⟨far, t⟩ := pos
      have hsite : rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega)
          (.inl (far, z.2)) t = z :=
        Prod.ext (Fin.ext (boundaryWirePosition_coordinate h').symm) rfl
      exact False.elim (hlookup (.inl (far, z.2)) t hsite (by
        cases far
        · exact hh'.symm
        · exact hh'))
  have hV (hh' : i = 0 ∨ i = 2) : boundaryWirePosition s z.2 = none := by
    cases h' : boundaryWirePosition s z.2 with
    | none => rfl
    | some pos =>
      obtain ⟨far, t⟩ := pos
      have hsite : rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega)
          (.inr (far, z.1)) t = z :=
        Prod.ext rfl (Fin.ext (boundaryWirePosition_coordinate h').symm)
      exact False.elim (hlookup (.inr (far, z.1)) t hsite (by
        cases far
        · exact hh'.symm
        · exact hh'))
  have hconst :
      boundaryWireConstraint hp w z.2.val 1 (boundaryWirePosition s z.1) φ (R 3) (R 1) ∧
      boundaryWireConstraint hp h z.1.val 0 (boundaryWirePosition s z.2) φ (R 2) (R 0) := by
    unfold nativeReferenceShellTensor at hη
    rw [dite_eq_left (Finset.mem_sdiff.mp v.property).1] at hη
    unfold nativeBoundaryReferenceSiteTensor boundaryReferenceSiteTensor at hη
    dsimp only at hη
    split at hη
    · rename_i h
      exact ⟨h.1, h.2.1⟩
    · exact (hη rfl).elim
  change R i = 0
  fin_cases i
  · have h := hconst.2
    rw [hV (Or.inl rfl)] at h
    exact h.2
  · have h := hconst.1
    rw [hH (Or.inl rfl)] at h
    exact h.2
  · have h := hconst.2
    rw [hV (Or.inr rfl)] at h
    exact h.1
  · have h := hconst.1
    rw [hH (Or.inr rfl)] at h
    exact h.1


/-- Once the outer bond labels are fixed, at most one incident virtual assignment contributes
to the shell contraction. -/
theorem nativeReferenceShellTensor_labels_unique {a b h w s p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) (χ : RectangleBoundaryLeg h w → Fin d)
    (η : ShellIncident (L := L) a b h w s → Fin d) (σ : ShellSite (L := L) a b h w s → Fin p)
    (hη : ∀ v, nativeReferenceShellTensor hp s hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) (σ v) ≠ 0)
    (hχ : ∀ e, η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e 0) = χ e) :
    η = nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ := by
  classical
  funext e
  by_cases he : e ∈ Set.range (nativeBoundaryShellIncidentAtlas hx hy hfit wfit hh hw hs)
  · obtain ⟨⟨leg, t⟩, rfl⟩ := he
    change η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs leg t) =
      nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
        (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs leg t)
    rw [nativeBoundaryShellExpectedLabels_on_path,
      nativeReferenceShellTensor_path_labels hp hx hy hfit wfit hh hw hs η σ hη, hχ]
  · rw [nativeBoundaryShellExpectedLabels_off_path hx hy hfit wfit hh hw hs χ _ he]
    have hsite : ∃ v : ShellSite (L := L) a b h w s, ∃ ie : IncidentEdge (torusGraph L L) v.val,
        ie.val = e.val := by
      rcases e.property with ht | hh'
      · exact ⟨⟨e.val.1.1, ht⟩, ⟨e.val, Or.inl rfl⟩, rfl⟩
      · exact ⟨⟨e.val.1.2, hh'⟩, ⟨e.val, Or.inr rfl⟩, rfl⟩
    obtain ⟨v, ie, hie⟩ := hsite
    obtain ⟨i, hi⟩ := torusIncidentLeg_surjective v.val ie
    have hv :
        (⟨(torusIncidentLeg v.val i).val, isRegionIncidentEdge_of_regionVertex _ v (torusIncidentLeg v.val i)⟩ :
          ShellIncident (L := L) a b h w s) = e :=
      Subtype.ext ((congrArg Subtype.val hi).trans hie)
    have hzero := nativeReferenceShellTensor_port_zero_off_path hp hx hy hfit wfit hh hw hs η v (σ v)
      (hη v) i (hv ▸ he)
    change η _ = 0 at hzero
    rwa [hv] at hzero

end PEPSProofs.GaugeGrouping
