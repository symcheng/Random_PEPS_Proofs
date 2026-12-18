import PEPSProofs.GaugeGroupingCorridorAdmissibility

/-! The native corridor contraction is the product of the three recorded matrix entries. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Corridor (a b w : ℕ) := (torusContiguousRectangle a b w 7 : Finset (TorusVertex L L))
private abbrev Internal (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ Corridor (L := L) a b w ∧ e.val.2 ∈ Corridor (L := L) a b w}
private abbrev Boundary (a b w : ℕ) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (Corridor (L := L) a b w) e}
private abbrev Sites (a b w : ℕ) := {v : TorusVertex L L // v ∈ Corridor (L := L) a b w}

private theorem wireCutLabels_off_cut_eq {X : Type*} {n : ℕ}
    (cut j : Fin n) (h : j ≠ cut) (a b : X) :
    wireCutLabels cut a b j.succ = wireCutLabels cut a b j.castSucc := by
  unfold wireCutLabels
  rw [Fin.val_succ, Fin.val_castSucc]
  have hn : j.val ≠ cut.val := fun he ↦ h (Fin.ext he)
  by_cases hj : j.val ≤ cut.val
  · rw [ite_eq_left hj, ite_eq_left (by omega : j.val + 1 ≤ cut.val)]
  · rw [ite_eq_right hj, ite_eq_right (by omega : ¬ j.val + 1 ≤ cut.val)]

private theorem nativeCorridorTensor_nonzero_physical_zero {a b w p d : ℕ} [NeZero p] [NeZero d]
    (hx : a + w ≤ L) (hy : b + 7 ≤ L)
    (v : Sites (L := L) a b w) (x : IncidentEdge (torusGraph L L) v.val → Fin d) (σ : Fin p)
    (h : nativeCorridorTensor hx hy v.val x σ ≠ 0) : σ = 0 := by
  unfold nativeCorridorTensor at h
  rw [dite_eq_left v.property, corridorReferenceSiteTensor_ne_zero_iff] at h
  exact h.1

set_option maxHeartbeats 1500000 in
open Classical in
/-- Inserting one matrix on each actual internal track bond evaluates exactly to their
three-wire product in open track coordinates, with zero in every spectator physical row. -/
theorem graphOpenInsertedRegion_nativeCorridor {a b n p d : ℕ} [NeZero p] [NeZero d]
    (ha : 0 < a) (hx : a + (n + 1) < L) (hy : b + 7 ≤ L) (h₇ : 7 < L)
    (θ : Boundary (L := L) a b (n + 1) → Fin d)
    (hθ : ∀ e, (¬ ∃ east i, gaugeStripTrack ha (by omega) hx hy east i = e) → θ e = 0)
    (σ : Sites (L := L) a b (n + 1) → Fin p)
    (cut : Fin 3 → Fin n) (K : Internal (L := L) a b (n + 1) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, (¬ ∃ i, e = nativeCorridorInternalBond hx.le hy i (cut i)) → K e = 1) :
    graphOpenInsertedRegion (Corridor a b (n + 1)) K (nativeCorridorTensor hx.le hy) θ σ =
      if σ = (fun _ ↦ 0) then
        ∏ i : Fin 3, K (nativeCorridorInternalBond hx.le hy i (cut i))
          (θ (gaugeStripTrack ha (by omega) hx hy true i))
          (θ (gaugeStripTrack ha (by omega) hx hy false i))
      else 0 := by
  classical
  let R := Corridor (L := L) a b (n + 1)
  let η₀ := nativeCorridorExpectedLabels ha hx hy h₇ θ cut
  let B : Fin 3 ↪ Internal (L := L) a b (n + 1) :=
    ⟨fun i ↦ nativeCorridorInternalBond hx.le hy i (cut i),
      fun i j h ↦ congrArg (fun q : Fin 3 × Fin n ↦ q.1)
        ((nativeCorridorInternalRail hx hy h₇).injective
          (show nativeCorridorInternalRail hx hy h₇ (i, cut i) =
            nativeCorridorInternalRail hx hy h₇ (j, cut j) from h))⟩
  let f (e : Internal (L := L) a b (n + 1)) := K e (η₀ e).1 (η₀ e).2
  have hnoncut (i : Fin 3) (j : Fin n) (hj : j ≠ cut i) :
      K (nativeCorridorInternalBond hx.le hy i j) = 1 := by
    apply hK
    rintro ⟨k,hk⟩
    have h := (nativeCorridorInternalRail hx hy h₇).injective
      (show nativeCorridorInternalRail hx hy h₇ (i, j) =
        nativeCorridorInternalRail hx hy h₇ (k, cut k) from hk)
    have hi : i = k := congrArg Prod.fst h
    subst k
    exact hj (congrArg Prod.snd h)
  have hone (e : Internal (L := L) a b (n + 1)) (h : e ∉ (Finset.univ : Finset (Fin 3)).map B) :
      f e = 1 := by
    have hk : K e = 1 := by
      apply hK
      rintro ⟨i,hi⟩
      exact h (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
    have hpair : (η₀ e).1 = (η₀ e).2 := by
      by_cases hrail : ∃ i j, e = nativeCorridorInternalBond hx.le hy i j
      · obtain ⟨i,j,rfl⟩ := hrail
        have hcut : j ≠ cut i := fun he ↦ h (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, by
          exact (congrArg (nativeCorridorInternalBond hx.le hy i) he).symm⟩)
        unfold η₀
        rw [nativeCorridorExpectedLabels_on_rail]
        exact wireCutLabels_off_cut_eq (cut i) j hcut _ _
      · unfold η₀
        rw [nativeCorridorExpectedLabels_off_rail ha hx hy h₇ θ cut e hrail]
    simp only [f, hk, Matrix.one_apply, hpair, ite_true]
  have hprod :
      (∏ e, f e) = ∏ i : Fin 3, K (nativeCorridorInternalBond hx.le hy i (cut i))
          (θ (gaugeStripTrack ha (by omega) hx hy true i))
          (θ (gaugeStripTrack ha (by omega) hx hy false i)) := by
    calc
      (∏ e, f e) = ∏ i : Fin 3, f (B i) := by
        rw [← Finset.prod_map]
        exact (Finset.prod_subset (Finset.subset_univ _) (fun e _ h ↦ hone e h)).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        unfold f η₀
        change K _ (nativeCorridorExpectedLabels ha hx hy h₇ θ cut
          (nativeCorridorInternalBond hx.le hy i (cut i))).1
          (nativeCorridorExpectedLabels ha hx hy h₇ θ cut (nativeCorridorInternalBond hx.le hy i (cut i))).2 = _
        rw [nativeCorridorExpectedLabels_on_rail]
        unfold nativeCorridorTrackLabels wireCutLabels
        rw [Fin.val_succ, Fin.val_castSucc, ite_eq_right (Nat.not_succ_le_self _), ite_eq_left (Nat.le_refl _)]
        rfl
  unfold graphOpenInsertedRegion
  rw [Finset.sum_eq_single η₀]
  · by_cases hσ : σ = fun _ ↦ 0
    · rw [ite_eq_left hσ, hσ]
      have hp₀ : (∏ v : Sites (L := L) a b (n + 1), nativeCorridorTensor hx.le hy v.val
          (regionalEndpointLabel R η₀ θ v) (0 : Fin p)) = 1 :=
        Finset.prod_eq_one fun v _ ↦ nativeCorridorTensor_expected_eq_one ha hx hy h₇ θ cut hθ v
      rw [hp₀, mul_one]
      exact hprod
    · rw [ite_eq_right hσ]
      have hzero : (∏ v : Sites (L := L) a b (n + 1), nativeCorridorTensor hx.le hy v.val
          (regionalEndpointLabel R η₀ θ v) (σ v)) = 0 := by
        by_contra hh
        apply hσ
        funext v
        exact nativeCorridorTensor_nonzero_physical_zero hx.le hy v _ _ fun h ↦
          hh (Finset.prod_eq_zero (Finset.mem_univ v) h)
      rw [hzero, mul_zero]
  · intro η _ hη
    by_contra hh
    apply hη
    apply nativeCorridorExpectedLabels_unique ha hx hy h₇ K η θ σ cut hnoncut
    · intro e he
      exact hh (by rw [Finset.prod_eq_zero (Finset.mem_univ e) he, zero_mul])
    · intro v hv
      exact hh (by rw [Finset.prod_eq_zero (Finset.mem_univ v) hv, mul_zero])
  · simp

end PEPSProofs.GaugeGrouping
