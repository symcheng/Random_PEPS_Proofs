import PEPSProofs.GaugeGroupingBoundaryShellContraction
import PEPSProofs.GaugeGroupingInsertedGluing

/-! Detach the physical boundary isometry while keeping every core insertion native. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Internal (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ R ∧ e.val.2 ∈ R}
private abbrev Joining (R S : Region (L := L)) := RegionJoiningEdge (Γ := torusGraph L L) R S
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

omit [Fact (2 < L)] in
private theorem finiteGluingBoundary_on_outer {X : Type*} {R S T : Region (L := L)}
    (fill : X) (μ : Joining R S → X) (θ : Boundary (R ∪ S) → X) (e : Boundary T)
    (he : IsRegionBoundaryEdge (R ∪ S) e.val) :
    finiteGluingBoundary R S T fill μ θ e = θ ⟨e.val, he⟩ := by
  classical
  have hn : ¬ ((e.val.1.1 ∈ R ∪ S ∧ e.val.1.2 ∈ R ∪ S) ∧
      ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) ∧ ¬ (e.val.1.1 ∈ S ∧ e.val.1.2 ∈ S)) :=
    he.elim (fun h hh ↦ h.2 hh.1.2) (fun h hh ↦ h.1 hh.1.1)
  unfold finiteGluingBoundary
  rw [dite_eq_right hn, dite_eq_left he]

omit [Fact (2 < L)] in
private theorem finiteGluingBoundary_on_join {X : Type*} {R S T : Region (L := L)}
    (fill : X) (μ : Joining R S → X) (θ : Boundary (R ∪ S) → X)
    (e : Boundary T) (j : Joining R S) (he : e.val = j.val) :
    finiteGluingBoundary R S T fill μ θ e = μ j := by
  classical
  unfold finiteGluingBoundary
  split
  · exact congrArg μ (Subtype.ext he)
  · exact False.elim (‹¬ _› (he ▸ j.property))

omit [Fact (2 < L)] in
private theorem boundary_left_outer_or_join {R S : Region (L := L)} (hd : Disjoint R S)
    (e : Boundary R) :
    IsRegionBoundaryEdge (R ∪ S) e.val ∨ ∃ j : Joining R S, j.val = e.val := by
  classical
  rcases e.property with hh | hh
  · by_cases hs : e.val.1.2 ∈ S
    · right
      exact ⟨⟨e.val, ⟨Finset.mem_union_left _ hh.1, Finset.mem_union_right _ hs⟩,
        fun h ↦ hh.2 h.2, fun h ↦ Finset.disjoint_left.mp hd hh.1 h.1⟩, rfl⟩
    · left
      exact Or.inl ⟨Finset.mem_union_left _ hh.1, fun h ↦ (Finset.mem_union.mp h).elim hh.2 hs⟩
  · by_cases hs : e.val.1.1 ∈ S
    · right
      exact ⟨⟨e.val, ⟨Finset.mem_union_right _ hs, Finset.mem_union_left _ hh.2⟩,
        fun h ↦ hh.1 h.1, fun h ↦ Finset.disjoint_left.mp hd hh.2 h.2⟩, rfl⟩
    · left
      exact Or.inr ⟨fun h ↦ (Finset.mem_union.mp h).elim hh.1 hs, Finset.mem_union_left _ hh.2⟩

/-- Each exposed core edge joins the shell to the core. -/
theorem gaugeReferenceCore_boundary_joining {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s)
    (e : Boundary (gaugeReferenceCore (L := L) a b h w s)) :
    ∃ j : Joining (gaugeReferenceShell a b h w s) (gaugeReferenceCore a b h w s), j.val = e.val := by
  obtain ⟨leg, he⟩ := gaugeReferenceCore_boundary_is_terminal hx hy hh hw hfit wfit e.val e.property
  have hInc : IsRegionIncidentEdge (gaugeReferenceShell a b h w s) e.val :=
    he ▸ rectangleBoundaryWireAtlas_incident_shell hx hy hfit wfit hh hw hs leg (Fin.last (2 * s))
  have hd := gaugeReferenceShell_disjoint_core (L := L) a b h w s
  rcases e.property with hb | hb <;> rcases hInc with hi | hi
  · exact (Finset.disjoint_left.mp hd hi hb.1).elim
  · exact ⟨⟨e.val, ⟨Finset.mem_union_right _ hb.1, Finset.mem_union_left _ hi⟩,
      fun h ↦ Finset.disjoint_left.mp hd h.1 hb.1, fun h ↦ hb.2 h.2⟩, rfl⟩
  · exact ⟨⟨e.val, ⟨Finset.mem_union_left _ hi, Finset.mem_union_right _ hb.2⟩,
      fun h ↦ Finset.disjoint_left.mp hd h.2 hb.2, fun h ↦ hb.1 h.1⟩, rfl⟩
  · exact (Finset.disjoint_left.mp hd hi hb.2).elim

private theorem gaugeReferenceShell_outer_atlas {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w)
    (e : Boundary (gaugeReferenceShell (L := L) a b h w s ∪ gaugeReferenceCore a b h w s)) :
    ∃ leg : RectangleBoundaryLeg h w,
      rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (leg, 0) = e.val := by
  have hb : IsRegionBoundaryEdge (torusContiguousRectangle a b w h) e.val :=
    gaugeReferenceShell_union_core (L := L) (a := a) (b := b) hh.le hw.le ▸ e.property
  let E := nativeRectangleBoundaryLegEquiv a b h w (by omega : 0 < w) (by omega : 0 < h) hx hy wfit hfit
  obtain ⟨leg, he⟩ := E.surjective ⟨e.val, hb⟩
  refine ⟨leg, ?_⟩
  change rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
    (rectangleBoundaryWireEdge (by omega : 2 * s ≤ h) (by omega : 2 * s ≤ w) (leg, 0)) = _
  rw [rectangleBoundaryWireEdge_outer _ _ (by omega : 0 < h) (by omega : 0 < w) hx hy]
  exact congrArg Subtype.val he


set_option maxHeartbeats 1200000 in
open Classical in
/-- Any nonzero seam assignment kills the shell coefficient. When its seam is zero,
the shell coefficient records exactly the digit configuration of the exterior labels. -/
theorem nativeReferenceShell_open_on_joining {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (θ : Boundary (gaugeReferenceShell (L := L) a b h w (Nat.clog p d) ∪
      gaugeReferenceCore a b h w (Nat.clog p d)) → Fin d)
    (μ : Joining (gaugeReferenceShell (L := L) a b h w (Nat.clog p d))
      (gaugeReferenceCore a b h w (Nat.clog p d)) → Fin d)
    (σ : Sites (gaugeReferenceShell (L := L) a b h w (Nat.clog p d)) → Fin p) :
    let S := gaugeReferenceShell (L := L) a b h w (Nat.clog p d)
    let C := gaugeReferenceCore (L := L) a b h w (Nat.clog p d)
    let θ₀ := finiteGluingBoundary S C S 0 (fun _ ↦ 0) θ
    let χ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs θ₀
    graphOpenRegionNetwork (nativeReferenceShellTensor (p := p) (d := d) (by omega) (Nat.clog p d) hx hy)
      S (finiteGluingBoundary S C S 0 μ θ) σ =
      if μ = (fun _ ↦ 0) ∧ σ = nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ
      then 1 else 0 := by
  classical
  let s := Nat.clog p d
  let S : Region (L := L) := gaugeReferenceShell a b h w s
  let C : Region (L := L) := gaugeReferenceCore a b h w s
  let Θ (q : Joining S C → Fin d) := finiteGluingBoundary S C S 0 q θ
  let χ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs (Θ fun _ ↦ 0)
  let ψ := nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ
  let η := nativeBoundaryShellExpectedLabels (p := p) hx hy hfit wfit hh hw hs χ
  have hd := gaugeReferenceShell_disjoint_core (L := L) a b h w s
  have hu := gaugeReferenceShell_union_core (L := L) (a := a) (b := b) hh.le hw.le
  have hχ : nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs (Θ μ) = χ := by
    funext e
    let edge := rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (e, 0)
    let v : Boundary S := ⟨edge, rectangleBoundaryWireAtlas_boundary_shell hx hy hfit wfit hh hw hs e⟩
    have he : IsRegionBoundaryEdge (S ∪ C) edge := by
      rw [hu]
      change IsRegionBoundaryEdge _ (rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireEdge (by omega : 2 * s ≤ h) (by omega : 2 * s ≤ w) (e, 0)))
      rw [rectangleBoundaryWireEdge_outer _ _ (by omega : 0 < h) (by omega : 0 < w) hx hy]
      exact (nativeRectangleBoundaryLegEquiv a b h w (by omega) (by omega) hx hy wfit hfit e).property
    change Θ μ v = Θ (fun _ ↦ 0) v
    unfold Θ
    rw [finiteGluingBoundary_on_outer 0 μ θ v he, finiteGluingBoundary_on_outer 0 (fun _ ↦ 0) θ v he]
  have hzero (j : Joining S C) (hb : IsRegionBoundaryEdge S j.val) :
      η ⟨j.val, isRegionBoundaryEdge_touches S hb⟩ = 0 := by
    obtain ⟨leg,hleg⟩ := gaugeReferenceCore_boundary_is_terminal hx hy hh hw hfit wfit j.val
      (regionJoiningEdge_boundary S C hd j).2
    have hj : nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs leg (Fin.last (2 * s)) =
        ⟨j.val, isRegionBoundaryEdge_touches S hb⟩ := Subtype.ext hleg
    rw [← hj]
    unfold η
    rw [nativeBoundaryShellExpectedLabels_on_path, Fin.val_last, checkerboardDigitsBefore_evenEnd]
    exact Fin.ext (residualLabel_final hp _)
  have hiff :
      (∀ e : Boundary S, η ⟨e.val, isRegionBoundaryEdge_touches S e.property⟩ = Θ μ e) ↔
        μ = (fun _ ↦ 0) := by
    constructor
    · intro h
      funext j
      let e : Boundary S := ⟨j.val, (regionJoiningEdge_boundary S C hd j).1⟩
      have ht := h e
      rw [hzero j e.property] at ht
      unfold Θ at ht
      rw [finiteGluingBoundary_on_join 0 μ θ e j rfl] at ht
      exact ht.symm
    · intro h e
      rw [h]
      rcases boundary_left_outer_or_join hd e with he | ⟨j,hj⟩
      · obtain ⟨leg,hleg⟩ := gaugeReferenceShell_outer_atlas hx hy hfit wfit hh hw ⟨e.val, he⟩
        have hk : nativeBoundaryShellPathEdge hx hy hfit wfit hh hw hs leg 0 =
            ⟨e.val, isRegionBoundaryEdge_touches S e.property⟩ := Subtype.ext hleg
        rw [← hk]
        unfold η
        rw [nativeBoundaryShellExpectedLabels_on_path, Fin.val_zero, checkerboardDigitsBefore_zero]
        have h0 : residualLabel d p 0 (χ leg) = χ leg := Fin.ext (by simp [residualLabel])
        rw [h0]
        unfold χ nativeBoundaryShellOuterLabels
        exact congrArg (Θ (fun _ ↦ 0)) (Subtype.ext hleg)
      · rw [show e = ⟨j.val, (regionJoiningEdge_boundary S C hd j).1⟩ from Subtype.ext hj.symm]
        unfold Θ
        rw [finiteGluingBoundary_on_join 0 (fun _ ↦ 0) θ _ j rfl]
        exact hzero j (regionJoiningEdge_boundary S C hd j).1
  dsimp only
  rw [nativeReferenceShell_open_contraction hp hx hy hfit wfit hh hw hs]
  rw [hχ]
  change (if (∀ e : Boundary S, η ⟨e.val, isRegionBoundaryEdge_touches S e.property⟩ = Θ μ e) ∧
      σ = ψ then (1 : ℂ) else 0) = _
  simp only [hiff]
  by_cases he : μ = (fun _ ↦ 0) ∧ σ = ψ
  · exact (ite_eq_left he).trans (ite_eq_left he).symm
  · exact (ite_eq_right he).trans (ite_eq_right he).symm

set_option maxHeartbeats 1500000 in
open Classical in
/-- Close the shell around an arbitrary native core. Its only effect is to write its
outer boundary labels into physical digits and impose zero on every core boundary leg.
Arbitrary recorded matrices internal to the core are retained. -/
theorem graphOpenInsertedRegion_shell_separate {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (hA : ∀ v ∈ gaugeReferenceShell a b h w (Nat.clog p d),
      A v = nativeReferenceShellTensor (by omega) (Nat.clog p d) hx hy v)
    (K : Internal (gaugeReferenceShell (L := L) a b h w (Nat.clog p d) ∪
      gaugeReferenceCore a b h w (Nat.clog p d)) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, ¬ (e.val.1.1 ∈ gaugeReferenceCore a b h w (Nat.clog p d) ∧
                  e.val.1.2 ∈ gaugeReferenceCore a b h w (Nat.clog p d)) → K e = 1)
    (θ : Boundary (gaugeReferenceShell (L := L) a b h w (Nat.clog p d) ∪
      gaugeReferenceCore a b h w (Nat.clog p d)) → Fin d)
    (σ : Sites (gaugeReferenceShell (L := L) a b h w (Nat.clog p d) ∪
      gaugeReferenceCore a b h w (Nat.clog p d)) → Fin p) :
    let S := gaugeReferenceShell (L := L) a b h w (Nat.clog p d)
    let C := gaugeReferenceCore (L := L) a b h w (Nat.clog p d)
    let θ₀ := finiteGluingBoundary S C S 0 (fun _ ↦ 0) θ
    let χ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs θ₀
    let σS (v : Sites S) := σ ⟨v.val, Finset.mem_union_left _ v.property⟩
    let σC (v : Sites C) := σ ⟨v.val, Finset.mem_union_right _ v.property⟩
    graphOpenInsertedRegion (S ∪ C) K A θ σ =
      if σS = nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ then
        graphOpenInsertedRegion C
          (fun e ↦ K ⟨e.val, Finset.mem_union_right _ e.property.1, Finset.mem_union_right _ e.property.2⟩)
          A (fun _ ↦ 0) σC
      else 0 := by
  classical
  let s := Nat.clog p d
  let S : Region (L := L) := gaugeReferenceShell a b h w s
  let C : Region (L := L) := gaugeReferenceCore a b h w s
  let χ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs
    (finiteGluingBoundary S C S 0 (fun _ ↦ 0) θ)
  let σS (v : Sites S) := σ ⟨v.val, Finset.mem_union_left _ v.property⟩
  let σC (v : Sites C) := σ ⟨v.val, Finset.mem_union_right _ v.property⟩
  let K_S (e : Internal S) := K
    ⟨e.val, Finset.mem_union_left _ e.property.1, Finset.mem_union_left _ e.property.2⟩
  let K_C (e : Internal C) := K
    ⟨e.val, Finset.mem_union_right _ e.property.1, Finset.mem_union_right _ e.property.2⟩
  have hd := gaugeReferenceShell_disjoint_core (L := L) a b h w s
  have hKS : K_S = fun _ ↦ 1 :=
    funext fun e ↦ hK _ (fun h ↦ Finset.disjoint_left.mp hd e.property.1 h.1)
  have hσ (μ : Joining S C → Fin d) :
      graphOpenInsertedRegion S K_S A (finiteGluingBoundary S C S 0 μ θ) σS =
        if μ = (fun _ ↦ 0) ∧ σS = nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ then 1 else 0 := by
    rw [hKS, graphOpenInsertedRegion_one,
      graphOpenRegionNetwork_congr_site S _ _ hA]
    exact nativeReferenceShell_open_on_joining hp hx hy hfit wfit hh hw hs θ μ σS
  dsimp only
  rw [graphOpenInsertedRegion_union_identity_seam 0 S C hd K (fun j ↦ hK _ j.property.2.2)]
  change (∑ μ : Joining S C → Fin d,
      graphOpenInsertedRegion S K_S A (finiteGluingBoundary S C S 0 μ θ) σS *
        graphOpenInsertedRegion C K_C A (finiteGluingBoundary S C C 0 μ θ) σC) =
    if σS = nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ then
      graphOpenInsertedRegion C K_C A (fun _ ↦ 0) σC else 0
  simp_rw [hσ]
  by_cases hψ : σS = nativeBoundaryShellExpectedPhysical hp hx hy hh hw χ
  · rw [ite_eq_left hψ, Finset.sum_eq_single (fun _ ↦ 0)]
    · rw [ite_eq_left ⟨rfl, hψ⟩, one_mul]
      have h₀ : finiteGluingBoundary S C C 0 (fun _ ↦ 0) θ = fun _ ↦ 0 := by
        funext e
        obtain ⟨j,hj⟩ := gaugeReferenceCore_boundary_joining hx hy hfit wfit hh hw hs e
        exact finiteGluingBoundary_on_join 0 (fun _ ↦ 0) θ e j hj.symm
      rw [h₀]
    · intro μ _ hm
      rw [ite_eq_right (fun h ↦ hm h.1), zero_mul]
    · simp
  · rw [ite_eq_right hψ]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hψ h.2), zero_mul]


/-- Reading the genuine outer bonds includes every boundary leg of the entire rectangle. -/
noncomputable def nativeBoundaryShellExteriorLabels {a b h w s d : ℕ} [NeZero d]
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * s < h) (hw : 4 * s < w) (hs : 0 < s) :
    (Boundary (gaugeReferenceShell (L := L) a b h w s ∪ gaugeReferenceCore a b h w s) → Fin d) ↪
      (RectangleBoundaryLeg h w → Fin d) where
  toFun θ := nativeBoundaryShellOuterLabels hx hy hfit wfit hh hw hs
    (finiteGluingBoundary _ _ _ 0 (fun _ ↦ 0) θ)
  inj' := by
    intro θ θ' hθ
    funext e
    obtain ⟨leg, hleg⟩ := gaugeReferenceShell_outer_atlas hx hy hfit wfit hh hw e
    let S : Region (L := L) := gaugeReferenceShell a b h w s
    let C : Region (L := L) := gaugeReferenceCore a b h w s
    let v : Boundary S :=
      ⟨rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (leg, 0),
        rectangleBoundaryWireAtlas_boundary_shell hx hy hfit wfit hh hw hs leg⟩
    have hv : IsRegionBoundaryEdge (S ∪ C) v.val := by
      change IsRegionBoundaryEdge (S ∪ C)
        (rectangleBoundaryWireAtlas hfit wfit (a : ZMod L) (b : ZMod L) hh hw (leg, 0))
      rw [hleg]
      exact e.property
    have he := congrFun hθ leg
    change finiteGluingBoundary S C S 0 (fun _ ↦ 0) θ v =
      finiteGluingBoundary S C S 0 (fun _ ↦ 0) θ' v at he
    rw [finiteGluingBoundary_on_outer 0 (fun _ ↦ 0) θ v hv,
      finiteGluingBoundary_on_outer 0 (fun _ ↦ 0) θ' v hv] at he
    have hev : (⟨v.val, hv⟩ : Boundary (S ∪ C)) = e := Subtype.ext hleg
    rwa [hev] at he

end PEPSProofs.GaugeGrouping
