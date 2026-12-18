import PEPSProofs.CheckerboardDetachedHaar
import PEPSProofs.CheckerboardDetachedRoot
import PEPSProofs.CheckerboardDetachedWeight
import PEPSProofs.CheckerboardStartingHaar

/-! Deletion of a selected endpoint with no fresh neighbors
(main.tex, lines 10125–10129). Both the Born and prescribed-outcome estimates use the same rotation. -/

open Matrix MeasureTheory
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierHaar
open CheckerboardStar (detached)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem checkerboard_measurable_observed {D p : ℕ} (d : Cut G) (H : Finset V) (h : H → Fin p)
    (B U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U) := by
  unfold Cut.observedErrorAt
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact ((continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2).measurable.comp
    (checkerboard_matrix_difference (measurable_bornDefect_selectedState d H U h)
      (measurable_bornDefect_selectedState d H B h))

theorem checkerboard_deleted_invariant {D p : ℕ} (c : Cut G) (x : V) (H : Finset V) (h : H → Fin p)
    (B U : Finset V) (z z' : gaussianGraphSamples G D p) (hz : ∀ y, y ≠ x → z' y = z y) :
    let d := c.fullDeletion x
    d.observedErrorAt (bornDefectRows (gaussianGraphRows z') H h) B U =
      d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U := by
  intro d
  have hd : x ∈ d.removed := Finset.mem_insert_self x c.removed
  have hs (W : Finset V) :
      d.selectedState (bornDefectRows (gaussianGraphRows z') H h) W =
      d.selectedState (bornDefectRows (gaussianGraphRows z) H h) W := by
    refine d.selectedState_congr ?_ (fun _ ↦ Iff.rfl)
    intro v
    have hne : v.val ≠ x := fun hEq ↦ v.property (hEq.symm ▸ hd)
    funext s i
    by_cases hv : v.val ∈ H <;> simp [bornDefectRows, hv, gaussianGraphRows, hz _ hne]
  unfold Cut.observedErrorAt
  rw [hs B, hs U]

/-- At a fixed history use either the parent Born weight or unit weight.
For the Born law the weight at x cancels only after summing histories. -/
theorem checkerboard_detached_fixed_of_plan {D p : ℕ} [NeZero D] {hD : 1 < D} {hdim : 2 ≤ p}
    (tilt : Bool) (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (h : H → Fin p)
    (B : Finset V) (hb : x ∈ B)
    (P : CBStartRowsAt hD (checkerboardRootOnly c x) black hdim)
    (C : ℝ) (hC : ∃ e : Endpoint D, cbStartList P = [e] ∧
      e.factor * (1 - 1 / (e.Dim : ℝ)) ≤ C) :
    let T := Finset.univ \ c.removed
    let w := fun z : gaussianGraphSamples G D p ↦
      if tilt then bornTiltWeight (gaussianGraphRows z) H T h else (1 : ℝ)
    let F := fun (d : Cut G) (z : gaussianGraphSamples G D p) ↦
      w z * d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
    (∫ z, F c z ∂gaussianGraphLaw G D p) ≤
      C * ∫ z, F (c.fullDeletion x) z ∂gaussianGraphLaw G D p := by
  intro T w F
  let _ : NeZero p := ⟨by omega⟩
  let μ := gaussianGraphLaw G D p
  let d := c.fullDeletion x
  let X := fun z : gaussianGraphSamples G D p ↦
    cbStartCompressed P (bornDefectRows (gaussianGraphRows z) H h) Finset.univ
  have hxr := c.root_not_removed x (c.selectedEndpoints_profile_pos x hx)
  have ha := (checkerboard_rootOnly_data c x hx).1
  obtain ⟨e, he, hprice⟩ := hC
  have hw₀ (z) : 0 ≤ w z := by
    unfold w
    split
    · exact bornTiltWeight_nonneg _ _ _ _
    · exact zero_le_one
  have hmw : Measurable w := by
    cases tilt
    · exact measurable_const
    · exact measurable_gaussianGraph_bornTiltWeight H T h
  have hi (b : Cut G) : Integrable (F b) μ := by
    cases tilt
    · simpa only [F, w, Bool.false_eq_true, ite_false, one_mul] using
        checkerboard_observed_integrable (G := G) (NeZero.ne D) b H h B Finset.univ
    · exact checkerboard_external_tilt_integrable (NeZero.ne D) hdim b H h B Finset.univ T
  have hz := gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D)
    (by omega : p ≠ 0) H h
  have hn (z) : 0 ≤ F d z :=
    mul_nonneg (hw₀ z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hprice (integral_nonneg hn))
  refine checkerboard_weighted_single_haar μ _ e he X (F d) (F c)
    (cbStart_compressed_measurable P H Finset.univ h)
    (hmw.mul (checkerboard_measurable_observed (D := D) d H h B Finset.univ))
    hn
    (hi d) (hi c) ?_ ?_
  · filter_upwards [hz] with z hpos
    exact cbStart_compressed_state P _ _ (Finset.subset_univ _) (hpos Finset.univ)
  · intro Q
    obtain ⟨R, hR, hfix, hr⟩ := cbStart_realization P Q H h hH Finset.univ (Finset.subset_univ _)
    refine ⟨R, hR, ?_⟩
    filter_upwards [hR.quasiMeasurePreserving.ae hz] with z hpos
    let A := bornDefectRows (gaussianGraphRows (R z)) H h
    have ht (W : Finset V) := Cut.cutGram_trace_ne_zero_of_partialContraction_pos A W (hpos W) d
    have hd := checkerboard_deleted_invariant c x H h B Finset.univ z (R z)
      (fun y hy ↦ hfix z y (by rw [ha]; exact Finset.notMem_singleton.mpr hy))
    have hw : w (R z) = w z := by
      unfold w
      exact congrArg (fun r ↦ if tilt then r else (1 : ℝ)) (hr z).1
    dsimp only [F, X]
    rw [checkerboard_detached_factor c x hxr A Finset.univ B hf (Finset.mem_univ _) hb
      (ht Finset.univ) (ht B), hd, hw, (hr z).2, mul_assoc, mul_comm (d.observedErrorAt _ _ _)]

theorem checkerboard_detached_fixed_rows {p : ℕ} (hdim : 2 ≤ p) (tilt : Bool) (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (h : H → Fin p)
    (B : Finset V) (hb : x ∈ B) :
    let T := Finset.univ \ c.removed
    let w := fun z : gaussianGraphSamples G 6 p ↦
      if tilt then bornTiltWeight (gaussianGraphRows z) H T h else (1 : ℝ)
    let F := fun (d : Cut G) (z : gaussianGraphSamples G 6 p) ↦
      w z * d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
    (∫ z, F c z ∂gaussianGraphLaw G 6 p) ≤
      (detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        ∫ z, F (c.fullDeletion x) z ∂gaussianGraphLaw G 6 p := by
  let a := checkerboardRootOnly c x
  let P := checkerboardStartingPlanRows hdim a black
  obtain ⟨ha, hp⟩ := checkerboard_rootOnly_data c x hx
  obtain ⟨e, he, hprice⟩ := cbStart_single_price P x ha
  rw [hp] at hprice
  exact checkerboard_detached_fixed_of_plan tilt c black x hx hf H hH h B hb P _ ⟨e, he, hprice⟩

/-- Sum fixed-history estimates with the same coefficient. Exchangeability
then replaces the parent tilt by the tilt of the deleted network. -/
theorem checkerboard_detached_average {D p : ℕ} [NeZero D] (hp : 2 ≤ p) (c : Cut G)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H B : Finset V) (C : ℝ)
    (hfixed : ∀ h : H → Fin p,
      let F := fun (a : Cut G) (z : gaussianGraphSamples G D p) ↦
        bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ c.removed) h *
          a.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
      (∫ z, F c z ∂gaussianGraphLaw G D p) ≤
        C * ∫ z, F (c.fullDeletion x) z ∂gaussianGraphLaw G D p) :
    checkerboardCutMean D c H Finset.univ B p ≤
      C * checkerboardCutMean D (c.fullDeletion x) H Finset.univ B p := by
  let _ : NeZero p := ⟨by omega⟩
  have hxr := c.root_not_removed x (c.selectedEndpoints_profile_pos x hx)
  rw [← checkerboard_detached_weight (NeZero.ne D) hp
    c x hxr hf H Finset.univ B (Finset.mem_univ _), checkerboardCutMean, ← mul_div_assoc,
    Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ ↦ hfixed h) (by positivity)

/-- The detached deletion price on the actual Born-weighted cut mean.
Neither the graph degree nor a lower bound on the number of spectators
is needed. -/
theorem checkerboard_detached_step_rows {p : ℕ} (hp : 2 ≤ p) (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (B : Finset V) (hb : x ∈ B) :
    checkerboardCutMean 6 c H Finset.univ B p ≤
      (detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardCutMean 6 (c.fullDeletion x) H Finset.univ B p := by
  exact checkerboard_detached_average hp c x hx hf H B _ fun h ↦
    checkerboard_detached_fixed_rows hp true c black x hx hf H hH h B hb

theorem checkerboard_detached_empty (c : Cut G) (x : V) (hf : c.freshNeighbors x = ∅)
    (hs : CheckerboardStar.spectators c x = ∅) : (c.fullDeletion x).selected = ∅ := by
  have ht : c.selected.filter (fun e ↦ e.1 ≠ x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp he
    have h : e.1 ∈ CheckerboardStar.spectators c x :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hm⟩
    simp [hs] at h
  simp [Cut.fullDeletion, Cut.child, Cut.eraseRoot, hf, ht]

/-- Prescribed outcomes have no Born weight and no sum over labels.
Taking the black set to be exactly H gives the retained physical dimension. -/
theorem checkerboard_detached_prescribed_rows {p : ℕ} (hp : 2 ≤ p) (c : Cut G)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (h : H → Fin p) (B : Finset V) (hb : x ∈ B) :
    let F := fun (d : Cut G) (z : gaussianGraphSamples G 6 p) ↦
      d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
    (∫ z, F c z ∂gaussianGraphLaw G 6 p) ≤
      (detached (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 : ℝ) *
        ∫ z, F (c.fullDeletion x) z ∂gaussianGraphLaw G 6 p := by
  intro F
  simpa only [F, Bool.false_eq_true, ite_false, one_mul] using
    checkerboard_detached_fixed_rows hp false c (fun v ↦ decide (v ∈ H)) x hx hf H
      (fun _ hv ↦ decide_eq_true hv) h B hb

theorem checkerboard_detached_fixed (tilt : Bool) (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (h : H → Fin 2)
    (B : Finset V) (hb : x ∈ B) :
    let T := Finset.univ \ c.removed
    let w := fun z : gaussianGraphSamples G 6 2 ↦
      if tilt then bornTiltWeight (gaussianGraphRows z) H T h else (1 : ℝ)
    let F := fun (d : Cut G) (z : gaussianGraphSamples G 6 2) ↦
      w z * d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
    (∫ z, F c z ∂gaussianGraphLaw G 6 2) ≤
      (detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        ∫ z, F (c.fullDeletion x) z ∂gaussianGraphLaw G 6 2 := by
  exact checkerboard_detached_fixed_rows (by decide : 2 ≤ 2) tilt c black x hx hf H hH h B hb

theorem checkerboard_detached_step (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (B : Finset V) (hb : x ∈ B) :
    checkerboardCutMean 6 c H Finset.univ B 2 ≤
      (detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardCutMean 6 (c.fullDeletion x) H Finset.univ B 2 := by
  exact checkerboard_detached_step_rows (by decide : 2 ≤ 2) c black x hx hf H hH B hb

theorem checkerboard_detached_prescribed (c : Cut G)
    (x : V) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (H : Finset V) (h : H → Fin 2) (B : Finset V) (hb : x ∈ B) :
    let F := fun (d : Cut G) (z : gaussianGraphSamples G 6 2) ↦
      d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
    (∫ z, F c z ∂gaussianGraphLaw G 6 2) ≤
      (detached (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 : ℝ) *
        ∫ z, F (c.fullDeletion x) z ∂gaussianGraphLaw G 6 2 := by
  exact checkerboard_detached_prescribed_rows (by decide : 2 ≤ 2) c x hx hf H h B hb

open TNLean.PEPS (TorusVertex torusGraph)

/-- With no spectators even the fixed-history error vanishes almost surely,
before any averaging or choice of a weight. -/
theorem checkerboard_detached_ae_zero {L D p : ℕ} [NeZero L] [Fact (1 < L)]
    [NeZero D] [NeZero p] (c : Cut (torusGraph L L))
    (x : TorusVertex L L) (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅)
    (hs : CheckerboardStar.spectators c x = ∅) (H : Finset (TorusVertex L L)) (h : H → Fin p)
    (B : Finset (TorusVertex L L)) (hb : x ∈ B) :
    ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p,
      c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ = 0 := by
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := torusGraph L L)
    (NeZero.ne D) (NeZero.ne p) H h] with z hz
  let A := bornDefectRows (gaussianGraphRows z) H h
  have ht (W) := Cut.cutGram_trace_ne_zero_of_partialContraction_pos A W (hz W) (c.fullDeletion x)
  have hxr := c.root_not_removed x (c.selectedEndpoints_profile_pos x hx)
  rw [checkerboard_detached_factor c x hxr A Finset.univ B hf (Finset.mem_univ _) hb
    (ht Finset.univ) (ht B), checkerboard_observed_empty A B Finset.univ _
      (checkerboard_detached_empty c x hf hs) hz, mul_zero]

end PEPSProofs.ReadoutBorn
