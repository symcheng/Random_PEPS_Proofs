import PEPSProofs.GaugeGroupingCorridorPorts
import PEPSProofs.GaugeGroupingWireCutContraction

/-! Copy constraints on actual corridor sites determine the inserted matrix's two labels. -/

open TNLean.PEPS ManyBody
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Corridor (a b w : ℕ) := (torusContiguousRectangle a b w 7 : Finset (TorusVertex L L))
private abbrev Internal (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ Corridor (L := L) a b w ∧ e.val.2 ∈ Corridor (L := L) a b w}
private abbrev Boundary (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Corridor (L := L) a b w) e}
private abbrev Sites (a b w : ℕ) := {v : TorusVertex L L // v ∈ Corridor (L := L) a b w}

private theorem nativeCorridorTensor_copy_at_track {a b w p d : ℕ} [NeZero p] [NeZero d]
    (hx : a + w ≤ L) (hy : b + 7 ≤ L) (i : Fin 3) (j : Fin w)
    (v := (rectangleWireGridSiteEquiv (L := L) hx hy) (j, gateTrackRow i))
    (hv : v = (rectangleWireGridSiteEquiv hx hy) (j, gateTrackRow i))
    (x : IncidentEdge (torusGraph L L) v.val → Fin d) (σ : Fin p)
    (h : nativeCorridorTensor hx hy v.val x σ ≠ 0) :
    x (torusIncidentLeg v.val 1) = x (torusIncidentLeg v.val 3) := by
  subst v
  rw [nativeCorridorTensor_chart, corridorReferenceSiteTensor_ne_zero_iff] at h
  have htrack : (j, gateTrackRow i).2 ∈ Set.range gateTrackRow := ⟨i,rfl⟩
  have hc := h.2.2.2
  rwa [ite_eq_left htrack] at hc

/-- The head and tail labels along a track are forced on either side of the selected cut. -/
theorem nativeCorridorInternalBond_labels_along_rail {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (i : Fin 3) (cut : Fin n)
    (K : Internal (L := L) a b (n + 1) → Matrix (Fin d) (Fin d) ℂ)
    (η : Internal (L := L) a b (n + 1) → Fin d × Fin d)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (σ : Sites (L := L) a b (n + 1) → Fin p)
    (hK : ∀ j : Fin n, j ≠ cut → K (nativeCorridorInternalBond hx.le hy i j) = 1)
    (hη₁ : ∀ e, K e (η e).1 (η e).2 ≠ 0)
    (hη₂ : ∀ v, nativeCorridorTensor hx.le hy v.val
      (regionalEndpointLabel (Corridor a b (n + 1)) η θ v) (σ v) ≠ 0) :
    ∀ j : Fin n, η (nativeCorridorInternalBond hx.le hy i j) =
      (wireCutLabels cut (θ (gaugeStripTrack ha (by omega) hx hy false i))
        (θ (gaugeStripTrack ha (by omega) hx hy true i)) j.succ,
       wireCutLabels cut (θ (gaugeStripTrack ha (by omega) hx hy false i))
        (θ (gaugeStripTrack ha (by omega) hx hy true i)) j.castSucc) := by
  let E := rectangleWireGridSiteEquiv hx.le hy
  let R := Corridor (L := L) a b (n + 1)
  let v (j : Fin (n + 1)) := E (j, gateTrackRow i)
  let west (j : Fin (n + 1)) := regionalEndpointLabel R η θ (v j) (torusIncidentLeg (v j).val 3)
  let east (j : Fin (n + 1)) := regionalEndpointLabel R η θ (v j) (torusIncidentLeg (v j).val 1)
  let left := θ (gaugeStripTrack ha (by omega : 0 < n + 1) hx hy false i)
  let right := θ (gaugeStripTrack ha (by omega : 0 < n + 1) hx hy true i)
  have hc (j : Fin (n + 1)) : east j = west j :=
    nativeCorridorTensor_copy_at_track hx.le hy i j (v j) rfl _ (σ (v j)) (hη₂ (v j))
  have hends : west 0 = left ∧ east (Fin.last n) = right :=
    nativeCorridorBoundaryPort_labels ha hx hy h₇ i η θ
  have hf (j : Fin n) :
      east j.castSucc = (η (nativeCorridorInternalBond hx.le hy i j)).2 ∧
      west j.succ = (η (nativeCorridorInternalBond hx.le hy i j)).1 :=
    nativeCorridorInternalBond_labels hx.le hy h₇ (by omega) i j η θ
  have hcopy (j : Fin n) (hj : j ≠ cut) : west j.succ = west j.castSucc := by
    have h := hη₁ (nativeCorridorInternalBond hx.le hy i j)
    rw [hK j hj, Matrix.one_apply] at h
    rw [(hc j.castSucc).symm, (hf j).1, (hf j).2]
    by_contra hneq
    exact h (ite_eq_right hneq)
  have hpath : west = wireCutLabels cut left right :=
    wireCutLabels_unique cut left right west hends.1 ((hc (Fin.last n)).symm.trans hends.2) hcopy
  intro j
  apply Prod.ext
  · rw [← (hf j).2, hpath]
  · rw [← (hf j).1, hc, hpath]

end PEPSProofs.GaugeGrouping
