import PEPSProofs.GaugeGroupingBoundaryShellAssignment

/-! The shell's physical outputs are exactly the boundary digits, padded by zero. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev ShellSite (a b h w s : ℕ) :=
  {v : TorusVertex L L // v ∈ gaugeReferenceShell a b h w s}
private abbrev ShellIncident (a b h w s : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionIncidentEdge (gaugeReferenceShell a b h w s) e}

private theorem boundaryDigitSites_eq_wireSite {h w s : ℕ} (hh : 4 * s < h) (hw : 4 * s < w)
    (e : RectangleBoundaryLeg h w) (i : Fin s) :
    boundaryDigitSites hh.le hw.le (e, i) =
      rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e
        (digitEmissionIndex (rectangleBoundaryWireOffset e) i) := by
  rcases e with ⟨far, y⟩ | ⟨far, x⟩ <;> cases far <;> rfl

/-- The physical digit sites, considered as native sites of the boundary shell. -/
def nativeBoundaryShellEmissionSites {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hh : 4 * s < h) (hw : 4 * s < w) :
    RectangleBoundaryLeg h w × Fin s ↪ ShellSite (L := L) a b h w s where
  toFun q := nativeBoundaryShellPathSite hx hy hh hw q.1
    (digitEmissionIndex (rectangleBoundaryWireOffset q.1) q.2)
  inj' := by
    rintro ⟨e,i⟩ ⟨e',i'⟩ he
    have hv := congrArg Subtype.val he
    change rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega) (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireSite _ _ e (digitEmissionIndex (rectangleBoundaryWireOffset e) i)) =
      rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega) (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireSite _ _ e' (digitEmissionIndex (rectangleBoundaryWireOffset e') i')) at hv
    rw [← boundaryDigitSites_eq_wireSite hh hw, ← boundaryDigitSites_eq_wireSite hh hw] at hv
    exact (boundaryDigitSites hh.le hw.le).injective ((rectangleWireGridSite _ _ a b).injective hv)

/-- The physical configuration singled out by an outer boundary label assignment. -/
noncomputable def nativeBoundaryShellExpectedPhysical {a b h w p d : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (χ : RectangleBoundaryLeg h w → Fin d) :
    ShellSite (L := L) a b h w (Nat.clog p d) → Fin p :=
  boundaryDigitsSiteEmbedding hp (nativeBoundaryShellEmissionSites hx hy hh hw) χ

/-- At a nonzero shell tensor the physical label of a site off the digit register is zero. -/
theorem nativeReferenceShellTensor_physical_zero_off_emission {a b h w s p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (hx : a + w ≤ L) (hy : b + h ≤ L)
    (hh : 4 * s < h) (hw : 4 * s < w)
    (η : ShellIncident (L := L) a b h w s → Fin d)
    (v : ShellSite (L := L) a b h w s) (φ : Fin p)
    (hη : nativeReferenceShellTensor hp s hx hy v.val (nativeBoundaryShellIncidentAssignment η v) φ ≠ 0)
    (hφ : v ∉ Set.range (nativeBoundaryShellEmissionSites hx hy hh hw)) : φ = 0 := by
  classical
  let E := rectangleWireGridSiteEquiv hx hy
  let z := E.symm ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
  have hv : (E z).val = v.val := congrArg Subtype.val (E.apply_symm_apply _)
  have hforbid (e : RectangleBoundaryLeg h w) (t : Fin (2 * s))
      (ht : t.val % 2 = (rectangleBoundaryWireOffset e).val)
      (hz : rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e t = z) :
      False := by
    let i : Fin s := ⟨t.val / 2, by have := t.isLt; omega⟩
    have hidx : digitEmissionIndex (rectangleBoundaryWireOffset e) i = t := by
      apply Fin.ext
      dsimp [digitEmissionIndex, i]
      omega
    apply hφ
    refine ⟨(e, i), Subtype.ext ?_⟩
    change rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega) (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e
        (digitEmissionIndex (rectangleBoundaryWireOffset e) i)) = v.val
    rw [hidx, hz]
    exact hv
  have hH : ¬ boundaryWireEmits w z.2.val 1 (boundaryWirePosition s z.1) := by
    intro h
    cases hp' : boundaryWirePosition s z.1 with
    | none => exact (hp' ▸ h).elim
    | some pos =>
      obtain ⟨far, t⟩ := pos
      rw [hp'] at h
      refine hforbid (.inl (far, z.2)) t h ?_
      exact Prod.ext (Fin.ext (boundaryWirePosition_coordinate hp').symm) rfl
  have hV : ¬ boundaryWireEmits h z.1.val 0 (boundaryWirePosition s z.2) := by
    intro h
    cases hp' : boundaryWirePosition s z.2 with
    | none => exact (hp' ▸ h).elim
    | some pos =>
      obtain ⟨far, t⟩ := pos
      rw [hp'] at h
      refine hforbid (.inr (far, z.1)) t h ?_
      exact Prod.ext rfl (Fin.ext (boundaryWirePosition_coordinate hp').symm)
  unfold nativeReferenceShellTensor at hη
  rw [dite_eq_left (Finset.mem_sdiff.mp v.property).1] at hη
  unfold nativeBoundaryReferenceSiteTensor boundaryReferenceSiteTensor at hη
  dsimp only at hη
  split at hη
  · rename_i hc
    exact hc.2.2 ⟨hH, hV⟩
  · exact (hη rfl).elim

/-- A nonzero shell term stores precisely the expected physical boundary digits. -/
theorem nativeReferenceShellTensor_physical_unique {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (χ : RectangleBoundaryLeg h w → Fin d)
    (η : ShellIncident (L := L) a b h w (Nat.clog p d) → Fin d)
    (σ : ShellSite (L := L) a b h w (Nat.clog p d) → Fin p)
    (hη : ∀ v, nativeReferenceShellTensor (by omega) (Nat.clog p d) hx hy v.val
      (nativeBoundaryShellIncidentAssignment η v) (σ v) ≠ 0)
    (hχ : ∀ e, η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e 0) = χ e) :
    σ = nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ := by
  classical
  funext v
  by_cases hv : v ∈ Set.range (nativeBoundaryShellEmissionSites hx hy hh hw)
  · obtain ⟨⟨e,i⟩, rfl⟩ := hv
    rw [nativeBoundaryShellExpectedPhysical, boundaryDigitsSiteEmbedding_apply_site]
    have hrecord := (nativeReferenceShellTensor_path_records hp rfl hx hy hfit wfit hh hw hs η σ hη e).2 i
    change σ (nativeBoundaryShellPathSite hx hy hh hw e (digitEmissionIndex (rectangleBoundaryWireOffset e) i)) = _
    simpa only [Fin.cast_eq_self, hχ] using hrecord
  · rw [nativeReferenceShellTensor_physical_zero_off_emission (by omega) hx hy hh hw η v (σ v) (hη v) hv]
    symm
    exact Function.extend_apply' (boundaryDigitsEmbedding _ hp χ) (fun _ ↦ 0) v hv

end PEPSProofs.GaugeGrouping
