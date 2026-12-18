import PEPSProofs.GaugeGroupingBoundaryShellPhysical

/-! The forced shell assignment satisfies the native tensor constraints. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev ShellSite (a b h w s : ℕ) :=
  {v : TorusVertex L L // v ∈ gaugeReferenceShell a b h w s}
private abbrev ShellIncident (a b h w s : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionIncidentEdge (gaugeReferenceShell a b h w s) e}

private theorem terminal_depth_of_inactive_port {n s : ℕ} (z : Fin n) (high far : Bool)
    (t : Fin (2 * s + 1)) (hz : boundaryWirePosition s z = none)
    (h : (if high then z.val + 1 else z.val) = if far then n - t.val else t.val) :
    t = Fin.last (2 * s) := by
  apply Fin.ext
  have ht := t.isLt
  have hh := (boundaryWirePosition_eq_none_iff z).mp hz
  rw [Fin.val_last]
  cases high <;> cases far <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> omega

/-- An inactive-axis port can meet a routed edge only at that wire's terminal depth. -/
private theorem inactive_port_hits_terminal {h w s : ℕ} (hh : 2 * s ≤ h) (hw : 2 * s ≤ w)
    (z : Fin w × Fin h) (i : Fin 4) (e : RectangleBoundaryLeg h w) (t : Fin (2 * s + 1))
    (hinactive : if i.val % 2 = 1 then boundaryWirePosition s z.1 = none
      else boundaryWirePosition s z.2 = none)
    (h : rectangleBoundaryWireEdge hh hw (e, t) = rectangleWireGridPort z i) :
    t = Fin.last (2 * s) := by
  rcases e with ⟨far, y⟩ | ⟨far, x⟩ <;> fin_cases i
  · cases far <;> cases h
  · cases far
    · exact terminal_depth_of_inactive_port z.1 true false t hinactive
        (congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))).symm
    · exact terminal_depth_of_inactive_port z.1 true true t hinactive
        (congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))).symm
  · cases far <;> cases h
  · cases far
    · exact terminal_depth_of_inactive_port z.1 false false t hinactive
        (congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))).symm
    · exact terminal_depth_of_inactive_port z.1 false true t hinactive
        (congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))).symm
  · cases far
    · exact terminal_depth_of_inactive_port z.2 true false t hinactive
        (congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj h))).symm
    · exact terminal_depth_of_inactive_port z.2 true true t hinactive
        (congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj h))).symm
  · cases far <;> cases h
  · cases far
    · exact terminal_depth_of_inactive_port z.2 false false t hinactive
        (congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj h))).symm
    · exact terminal_depth_of_inactive_port z.2 false true t hinactive
        (congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj h))).symm
  · cases far <;> cases h

/-- Inactive ports have zero expected virtual labels, including at a terminal edge. -/
private theorem nativeBoundaryShellExpectedLabels_inactive {a b h w p d : ℕ} [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (χ : RectangleBoundaryLeg h w → Fin d) (v : ShellSite (L := L) a b h w (Nat.clog p d))
    (z : Fin w × Fin h) (hv : rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L) z = v.val)
    (i : Fin 4) (hinactive : if i.val % 2 = 1 then boundaryWirePosition (Nat.clog p d) z.1 = none
      else boundaryWirePosition (Nat.clog p d) z.2 = none) :
    nativeBoundaryShellIncidentAssignment
      (nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ) v
        (torusIncidentLeg v.val i) = 0 := by
  let e : ShellIncident (L := L) a b h w (Nat.clog p d) :=
    ⟨(torusIncidentLeg v.val i).val, isRegionIncidentEdge_of_regionVertex _ v (torusIncidentLeg v.val i)⟩
  change nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ e = 0
  by_cases he : e ∈ Set.range (nativeBoundaryShellIncidentAtlas hx hy hfit wfit hh hw hs)
  · obtain ⟨⟨leg,t⟩, he⟩ := he
    have hports := rectangleWireGridEdge_ports hfit wfit (a : ZMod L) (b : ZMod L) z i
    have ha := congrArg Subtype.val he
    change rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireEdge (by omega : 2 * Nat.clog p d ≤ h) (by omega : 2 * Nat.clog p d ≤ w) (leg, t))
        = (torusIncidentLeg v.val i).val at ha
    have hgrid := (rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)).injective
      (ha.trans ((congrArg (fun v ↦ (torusIncidentLeg v i).val) hv).symm.trans hports.symm))
    have ht := inactive_port_hits_terminal _ _ z i leg t hinactive hgrid
    rw [← he]
    change nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
      (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs leg t) = 0
    rw [nativeBoundaryShellExpectedLabels_on_path, ht, Fin.val_last, checkerboardDigitsBefore_evenEnd]
    exact Fin.ext (residualLabel_final hp _)
  · exact nativeBoundaryShellExpectedLabels_off_path hx hy hfit wfit hh hw hs χ e he


/-- At every native shell vertex, the boundary labels propagated through their digit paths
and the corresponding physical configuration satisfy the local tensor with coefficient one. -/
theorem nativeReferenceShellTensor_expected_eq_one {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (χ : RectangleBoundaryLeg h w → Fin d) (v : ShellSite (L := L) a b h w (Nat.clog p d)) :
    nativeReferenceShellTensor (by omega) (Nat.clog p d) hx hy v.val
      (nativeBoundaryShellIncidentAssignment
        (nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ) v)
      (nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ v) = 1 := by
  classical
  let s := Nat.clog p d
  let w₀ : 2 * s ≤ w := by dsimp [s]; omega
  let h₀ : 2 * s ≤ h := by dsimp [s]; omega
  let E := rectangleWireGridSiteEquiv hx hy
  let z := E.symm ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
  have hv : (rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L) z) = v.val :=
    congrArg Subtype.val (E.apply_symm_apply _)
  let ψ := nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ
  let η := nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
  let A (i : Fin 4) := nativeBoundaryShellIncidentAssignment η v (torusIncidentLeg v.val i)
  have hphysical (e : RectangleBoundaryLeg h w) (i : Fin s) :
      ψ (nativeBoundaryShellPathSite hx hy hh hw e (digitEmissionIndex (rectangleBoundaryWireOffset e) i)) =
        encodedDigits hp (χ e) i :=
    boundaryDigitsSiteEmbedding_apply_site hp (nativeBoundaryShellEmissionSites hx hy hh hw) χ e i
  have hrelay (e : RectangleBoundaryLeg h w) (t : Fin (2 * s))
      (hsite : rectangleBoundaryWireSite h₀ w₀ e t = z) :
      digitWireStep (by omega) (rectangleBoundaryWireOffset e) t.val (ψ v)
        (A (boundaryWireInputPort e)) (A (boundaryWireOutputPort e)) := by
    have hv' : (nativeBoundaryShellPathSite hx hy hh hw e t) = v := by
      apply Subtype.ext
      change rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireSite h₀ w₀ e t) = v.val
      rw [hsite, hv]
    have hports := rectangleBoundaryWireEdge_nativePorts hfit wfit (a : ZMod L) (b : ZMod L) h₀ w₀ e t
    have hi : A (boundaryWireInputPort e) =
        η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t.castSucc) := by
      apply congrArg η
      apply Subtype.ext
      exact (congrArg (fun y ↦ (torusIncidentLeg y (boundaryWireInputPort e)).val)
        (congrArg Subtype.val hv').symm).trans hports.1
    have ho : A (boundaryWireOutputPort e) =
        η (nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs e t.succ) := by
      apply congrArg η
      apply Subtype.ext
      exact (congrArg (fun y ↦ (torusIncidentLeg y (boundaryWireOutputPort e)).val)
        (congrArg Subtype.val hv').symm).trans hports.2
    rw [hi, ho, ← hv']
    unfold η
    rw [nativeBoundaryShellExpectedLabels_on_path, nativeBoundaryShellExpectedLabels_on_path]
    exact digitRelayAssignment_step hp (rectangleBoundaryWireOffset e) (χ e)
      (fun i ↦ ψ (nativeBoundaryShellPathSite hx hy hh hw e i)) (hphysical e) t
  have hH : boundaryWireConstraint (by omega) w z.2.val 1 (boundaryWirePosition s z.1) (ψ v) (A 3) (A 1) := by
    cases hpos : boundaryWirePosition s z.1 with
    | none =>
      exact ⟨nativeBoundaryShellExpectedLabels_inactive hp hx hy hfit wfit hh hw hs χ v z hv 3 hpos,
        nativeBoundaryShellExpectedLabels_inactive hp hx hy hfit wfit hh hw hs χ v z hv 1 hpos⟩
    | some pos =>
      obtain ⟨far, t⟩ := pos
      have hp' : rectangleBoundaryWireSite h₀ w₀ (.inl (far, z.2)) t = z :=
        Prod.ext (Fin.ext (boundaryWirePosition_coordinate hpos).symm) rfl
      have h := hrelay (.inl (far, z.2)) t hp'
      cases far <;> exact h
  have hV : boundaryWireConstraint (by omega) h z.1.val 0 (boundaryWirePosition s z.2) (ψ v) (A 2) (A 0) := by
    cases hpos : boundaryWirePosition s z.2 with
    | none =>
      exact ⟨nativeBoundaryShellExpectedLabels_inactive hp hx hy hfit wfit hh hw hs χ v z hv 2 hpos,
        nativeBoundaryShellExpectedLabels_inactive hp hx hy hfit wfit hh hw hs χ v z hv 0 hpos⟩
    | some pos =>
      obtain ⟨far, t⟩ := pos
      have hp' : rectangleBoundaryWireSite h₀ w₀ (.inr (far, z.1)) t = z :=
        Prod.ext rfl (Fin.ext (boundaryWirePosition_coordinate hpos).symm)
      have h := hrelay (.inr (far, z.1)) t hp'
      cases far <;> exact h
  have hP : (¬ boundaryWireEmits w z.2.val 1 (boundaryWirePosition s z.1) ∧
      ¬ boundaryWireEmits h z.1.val 0 (boundaryWirePosition s z.2)) → ψ v = 0 := by
    intro hNoEmit
    apply Function.extend_apply' (boundaryDigitsEmbedding _ hp χ) (fun _ ↦ 0) v
    rintro ⟨⟨e,i⟩, he⟩
    let t := digitEmissionIndex (rectangleBoundaryWireOffset e) i
    have ht : t.val % 2 = (rectangleBoundaryWireOffset e).val := by
      dsimp [t, digitEmissionIndex]
      have := (rectangleBoundaryWireOffset e).isLt
      omega
    have hz : rectangleBoundaryWireSite h₀ w₀ e t = z :=
      (rectangleWireGridSite hfit.le wfit.le (a : ZMod L) (b : ZMod L)).injective
        ((congrArg Subtype.val he).trans hv.symm)
    rcases e with ⟨far,y⟩ | ⟨far,x⟩
    · apply hNoEmit.1
      rw [← hz]
      change boundaryWireEmits w y.val 1 (boundaryWirePosition s (boundaryWireAxisSite w₀ far t))
      rw [boundaryWirePosition_axisSite hw far t]
      exact ht
    · apply hNoEmit.2
      rw [← hz]
      change boundaryWireEmits h x.val 0 (boundaryWirePosition s (boundaryWireAxisSite h₀ far t))
      rw [boundaryWirePosition_axisSite hh far t]
      exact ht
  unfold nativeReferenceShellTensor
  rw [dite_eq_left (Finset.mem_sdiff.mp v.property).1]
  unfold nativeBoundaryReferenceSiteTensor boundaryReferenceSiteTensor
  dsimp only
  exact ite_eq_left ⟨hH, hV, hP⟩

end PEPSProofs.GaugeGrouping
