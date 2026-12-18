import PEPSProofs.GaugeGroupingTileTracks
import PEPSProofs.GaugeGroupingRectangleSeam

/-! Appending a gate tile to a native three-wire strip. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Joining (R S : Region (L := L)) := RegionJoiningEdge (Γ := torusGraph L L) R S

omit [Fact (2 < L)] in
private theorem finiteGluingBoundary_apply_joining {d : ℕ} [NeZero d]
    {R S T : Region (L := L)} (μ : Joining R S → Fin d) (θ : Boundary (R ∪ S) → Fin d)
    (e : Boundary T) (j : Joining R S) (h : e.val = j.val) :
    finiteGluingBoundary R S T 0 μ θ e = μ j := by
  classical
  unfold finiteGluingBoundary
  split
  · next h' => exact congrArg μ (Subtype.ext h)
  · next h' => exact (h' (h ▸ j.property)).elim

omit [Fact (2 < L)] in
private theorem finiteGluingBoundary_congr_not_joining {d : ℕ} [NeZero d]
    {R S T : Region (L := L)} (μ μ' : Joining R S → Fin d) (θ : Boundary (R ∪ S) → Fin d)
    (e : Boundary T) (h : ¬ ∃ j : Joining R S, e.val = j.val) :
    finiteGluingBoundary R S T 0 μ θ e = finiteGluingBoundary R S T 0 μ' θ e := by
  classical
  unfold finiteGluingBoundary
  split
  · next h' => exact (h ⟨⟨e.val, h'⟩, rfl⟩).elim
  · rfl

/-- A gate appended to a native open region is multiplied on the outgoing track index.
The theorem keeps all inherited external boundary data in the left factor. -/
theorem graphOpenRegionNetwork_append_gateTile {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (R : Region (L := L)) (S := gateTileTorusRegion hL a b)
    (hS : S = gateTileTorusRegion hL a b) (hd : Disjoint R S)
    (E : Fin 7 ≃ Joining R S)
    (hE : ∀ j, (E j).val = gateTileTorusEdge hL a b (.inl (0, j)))
    (hA : ∀ v ∈ S, A v = nativeGateTileTensor hL a b upper G v)
    (θ : Boundary (R ∪ S) → Fin d)
    (hθ : ∀ e : Boundary S,
      (¬ ∃ east i, (nativeGateTileTrack hL a b east i).val = e.val) →
        finiteGluingBoundary R S S 0 (fun _ ↦ 0) θ e = 0) :
    graphOpenRegionNetwork A (R ∪ S) θ (fun _ ↦ 0) =
      ∑ x : Fin 3 → Fin d,
        graphOpenRegionNetwork A R (finiteGluingBoundary R S R 0 (fillGateTrackRow x ∘ E.symm) θ)
          (fun _ ↦ 0) *
        gateTileTrackMatrix upper G
          (fun i ↦ finiteGluingBoundary R S S 0 (fun _ ↦ 0) θ
            ⟨(nativeGateTileTrack hL a b true i).val, hS ▸ (nativeGateTileTrack hL a b true i).property⟩) x := by
  classical
  subst S
  let S := gateTileTorusRegion hL a b
  let θR (μ : Joining R S → Fin d) := finiteGluingBoundary R S R 0 μ θ
  let θS (μ : Joining R S → Fin d) := finiteGluingBoundary R S S 0 μ θ
  have hwest (μ : Joining R S → Fin d) (j : Fin 7) :
      θS μ ⟨gateTileTorusEdge hL a b (.inl (0, j)),
        (gateTileTorusEdge_boundary_iff hL a b _).2 (Or.inl rfl)⟩ = μ (E j) :=
    finiteGluingBoundary_apply_joining μ θ _ (E j) (hE j).symm
  have hwestTrack (μ : Joining R S → Fin d) (i : Fin 3) :
      θS μ (nativeGateTileTrack hL a b false i) = μ (E (gateTrackRow i)) :=
    hwest μ (gateTrackRow i)
  have heast (μ : Joining R S → Fin d) (i : Fin 3) :
      θS μ (nativeGateTileTrack hL a b true i) =
        θS (fun _ ↦ 0) (nativeGateTileTrack hL a b true i) := by
    apply finiteGluingBoundary_congr_not_joining
    rintro ⟨e, he⟩
    have hg := he.trans ((congrArg Subtype.val (E.apply_symm_apply e)).symm.trans (hE (E.symm e)))
    have hport := (gateTileTorusEdge hL a b).injective hg
    have hx := congrArg Prod.fst (Sum.inl.inj hport)
    exact (by decide : (6 : Fin 7) ≠ 0) hx
  have hz (μ : Joining R S → Fin d) (hn : ¬ ∀ j, j ∉ Set.range gateTrackRow → μ (E j) = 0) :
      graphOpenRegionNetwork A S (θS μ) (fun _ ↦ 0) = 0 := by
    rw [graphOpenRegionNetwork_congr_site S (θS μ) (fun _ ↦ 0) hA]
    push Not at hn
    obtain ⟨j, hj, hμ⟩ := hn
    apply nativeGateTile_openRegion_zero_of_inactive hL a b upper G (θS μ)
      (.inl (0, j)) (Or.inl rfl) (gateTile_west_inactive upper j hj)
    rwa [hwest]
  rw [graphOpenRegionNetwork_union_trackSeam A R S hd θ (fun _ ↦ 0) E hz]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let μ := fillGateTrackRow x ∘ E.symm
  change graphOpenRegionNetwork A R (θR μ) (fun _ ↦ 0) *
    graphOpenRegionNetwork A S (θS μ) (fun _ ↦ 0) = _
  have hs (e : Boundary S) (h : ¬ ∃ east i, nativeGateTileTrack hL a b east i = e) :
      θS μ e = 0 := by
    change finiteGluingBoundary R S S 0 μ θ e = 0
    by_cases he : ∃ j : Joining R S, e.val = j.val
    · obtain ⟨j, hj⟩ := he
      rw [finiteGluingBoundary_apply_joining μ θ e j hj]
      refine fillGateTrackRow_offTrack x (E.symm j) ?_
      rintro ⟨i, hi⟩
      apply h
      refine ⟨false, i, Subtype.ext ?_⟩
      have hji : E (gateTrackRow i) = j := by rw [hi, E.apply_symm_apply]
      exact (hE (gateTrackRow i)).symm.trans ((congrArg Subtype.val hji).trans hj.symm)
    · rw [finiteGluingBoundary_congr_not_joining μ (fun _ ↦ 0) θ e he]
      exact hθ e (fun ⟨east, i, hi⟩ ↦ h ⟨east, i, Subtype.ext hi⟩)
  have hinput : θS μ ∘ nativeGateTileTrack hL a b false = x := by
    funext i
    rw [Function.comp_apply, hwestTrack]
    change fillGateTrackRow x (E.symm (E (gateTrackRow i))) = x i
    rw [E.symm_apply_apply, fillGateTrackRow_gateTrackRow]
  have houtput : θS μ ∘ nativeGateTileTrack hL a b true =
      θS (fun _ ↦ 0) ∘ nativeGateTileTrack hL a b true := funext (heast μ)
  rw [graphOpenRegionNetwork_congr_site S (θS μ) (fun _ ↦ 0) hA,
    nativeGateTile_openRegion_tracks hL a b upper G _ hs, hinput, houtput]
  rfl

end PEPSProofs.GaugeGrouping
