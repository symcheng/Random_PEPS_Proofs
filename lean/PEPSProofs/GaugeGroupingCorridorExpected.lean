import PEPSProofs.GaugeGroupingCorridorOffTrack

/-! The unique native virtual assignment of the corridor for fixed boundary labels. -/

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

/-- The interior corridor coordinates distinguish all native rail bonds. -/
noncomputable def nativeCorridorInternalRail {a b n : ℕ}
    (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L) :
    Fin 3 × Fin n ↪ Internal (L := L) a b (n + 1) where
  toFun z := nativeCorridorInternalBond hx.le hy z.1 z.2
  inj' := by
    intro x y he
    have hv := congrArg Subtype.val he
    have hw : n + 1 < L := by omega
    have he' := (nativeCorridorRail_succ h₇ hw a b x.1 x.2.castSucc).trans
      (hv.trans (nativeCorridorRail_succ h₇ hw a b y.1 y.2.castSucc).symm)
    have hrail := (nativeCorridorRail h₇ hw (a : ZMod L) (b : ZMod L)).injective he'
    have hi := congrArg (fun q : Fin 3 × Fin (n + 2) ↦ q.1) hrail
    have hj := congrArg (fun q : Fin 3 × Fin (n + 2) ↦ q.2) hrail
    exact Prod.ext hi ((Fin.castSucc_injective _) ((Fin.succ_injective _) hj))

/-- At each site of a rail, its label is supplied by the boundary on the same side of the cut. -/
noncomputable def nativeCorridorTrackLabels {a b n d : ℕ}
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d)
    (cut : Fin 3 → Fin n) (k : Fin 3) : Fin (n + 1) → Fin d :=
  wireCutLabels (cut k) (θ (gaugeStripTrack ha (by omega) hx hy false k))
    (θ (gaugeStripTrack ha (by omega) hx hy true k))

/-- Non-rail edges carry two zeros. Rail edges carry the copied head and tail labels. -/
noncomputable def nativeCorridorExpectedLabels {a b n d : ℕ} [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n) :
    Internal (L := L) a b (n + 1) → Fin d × Fin d :=
  Function.extend (nativeCorridorInternalRail hx hy h₇)
    (fun z ↦ (nativeCorridorTrackLabels ha hx hy θ cut z.1 z.2.succ,
      nativeCorridorTrackLabels ha hx hy θ cut z.1 z.2.castSucc)) (fun _ ↦ (0, 0))

theorem nativeCorridorExpectedLabels_on_rail {a b n d : ℕ} [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n) (i : Fin 3) (j : Fin n) :
    nativeCorridorExpectedLabels ha hx hy h₇ θ cut (nativeCorridorInternalBond hx.le hy i j) =
      (nativeCorridorTrackLabels ha hx hy θ cut i j.succ,
       nativeCorridorTrackLabels ha hx hy θ cut i j.castSucc) :=
  (nativeCorridorInternalRail hx hy h₇).injective.extend_apply _ _ (i,j)

theorem nativeCorridorExpectedLabels_off_rail {a b n d : ℕ} [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (cut : Fin 3 → Fin n)
    (e : Internal (L := L) a b (n + 1))
    (hoff : ¬ ∃ i, ∃ j, e = nativeCorridorInternalBond hx.le hy i j) :
    nativeCorridorExpectedLabels ha hx hy h₇ θ cut e = (0,0) := by
  apply Function.extend_apply' _ _ e
  rintro ⟨⟨i,j⟩,h⟩
  exact hoff ⟨i,j,h.symm⟩

/-- Every nonzero native corridor term has the same internal assignment. -/
theorem nativeCorridorExpectedLabels_unique {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (K : Internal (L := L) a b (n + 1) → Matrix (Fin d) (Fin d) ℂ)
    (η : Internal (L := L) a b (n + 1) → Fin d × Fin d)
    (θ : Boundary (L := L) a b (n + 1) → Fin d) (σ : Sites (L := L) a b (n + 1) → Fin p)
    (cut : Fin 3 → Fin n) (hK : ∀ i j, j ≠ cut i → K (nativeCorridorInternalBond hx.le hy i j) = 1)
    (hη₁ : ∀ e, K e (η e).1 (η e).2 ≠ 0)
    (hη₂ : ∀ v, nativeCorridorTensor hx.le hy v.val
      (regionalEndpointLabel (Corridor a b (n + 1)) η θ v) (σ v) ≠ 0) :
    η = nativeCorridorExpectedLabels ha hx hy h₇ θ cut := by
  classical
  funext e
  by_cases h : ∃ i, ∃ j, e = nativeCorridorInternalBond hx.le hy i j
  · obtain ⟨i,j,rfl⟩ := h
    rw [nativeCorridorExpectedLabels_on_rail]
    exact nativeCorridorInternalBond_labels_along_rail ha hx hy h₇ i (cut i) K η θ σ
      (hK i) hη₁ hη₂ j
  · rw [nativeCorridorExpectedLabels_off_rail ha hx hy h₇ θ cut e h]
    exact nativeCorridorInternalBond_labels_off_rail ha hx hy h₇ η θ σ hη₂ e h

end PEPSProofs.GaugeGrouping
