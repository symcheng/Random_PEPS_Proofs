import PEPSProofs.BornSparseBallArithmetic
import PEPSProofs.BornTiltLocalization
import PEPSProofs.CheckerboardProjectionMean
import PEPSProofs.FrontierGraphChannel

/-! In the no-fresh-edge case of the checkerboard deletion bound,
the isolated site's Born ratio has mean one against the child error.
The history may contain the site or omit it. -/

open MeasureTheory

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] in
/-- Exchange just the outcome at x between two copies of a sharp history.
A normalized weight local to x cancels against any function off x. -/
theorem checkerboard_detached_exchange (hp : p ≠ 0) (H : Finset V) (x : V)
    (w g : (H → Fin p) → ℝ) (hw : ∑ h, w h = (p : ℝ) ^ H.card)
    (hlocal : ∀ h k, (∀ i : H, i.val = x → h i = k i) → w h = w k)
    (hoff : ∀ h k, (∀ i : H, i.val ≠ x → h i = k i) → g h = g k) :
    ∑ h, w h * g h = ∑ h, g h := by
  let swap (h k : H → Fin p) := fun i : H ↦ if i.val = x then k i else h i
  let s := fun q : (H → Fin p) × (H → Fin p) ↦ (swap q.1 q.2, swap q.2 q.1)
  have hs : Function.Involutive s := by
    intro q
    apply Prod.ext <;> funext i <;> by_cases hi : i.val = x <;> simp [s, swap, hi]
  let e := hs.toPerm s
  have hpoint (q) : w (e q).1 * g (e q).1 = w q.2 * g q.1 := by
    exact congrArg₂ (· * ·) (hlocal _ _ fun i hi ↦ by simp [e, s, swap, hi])
      (hoff _ _ fun i hi ↦ by simp [e, s, swap, hi])
  have hsum := Equiv.sum_comp e (fun q ↦ w q.1 * g q.1)
  simp only [hpoint] at hsum
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, hw, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
    Nat.cast_pow, mul_assoc, ← Finset.mul_sum] at hsum
  exact mul_left_cancel₀ (pow_ne_zero H.card (Nat.cast_ne_zero.mpr hp)) hsum.symm

omit [Fintype V] in
theorem checkerboard_defect_agree (A : SiteRows G D p) (H : Finset V)
    (h k : H → Fin p) (v : V) (ha : ∀ hv : v ∈ H, h ⟨v, hv⟩ = k ⟨v, hv⟩) :
    bornDefectRows A H h v = bornDefectRows A H k v := by
  funext s
  by_cases hv : v ∈ H
  · simp only [bornDefectRows, dite_eq_left hv, ha hv]
  · simp only [bornDefectRows, dite_eq_right hv]

theorem checkerboard_detached_ratio (A : SiteRows G D p) (hD : D ≠ 0)
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (hf : c.freshNeighbors x = ∅)
    (H U : Finset V) (hu : x ∈ U) (h : H → Fin p) :
    bornTiltWeight A H (U \ c.removed) h =
      bornTiltWeight A H {x} h * bornTiltWeight A H (U \ (c.fullDeletion x).removed) h := by
  let T := U \ (c.fullDeletion x).removed
  have ht (y : V) : y ∈ T ↔ y ∈ U ∧ y ≠ x ∧ y ∉ c.removed := by
    change y ∈ U \ insert x c.removed ↔ _
    simp
  have hdis : Disjoint ({x} : Finset V) T := by simp [ht]
  have hsep : ∀ v ∈ ({x} : Finset V), ∀ y ∈ T, ¬G.Adj v y := by
    intro v hv y hy hadj
    rw [Finset.mem_singleton.mp hv] at hadj
    have hm : y ∈ c.freshNeighbors x :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, ((ht y).mp hy).2.2⟩
    simp [hf] at hm
  have hu' : U \ c.removed = {x} ∪ T := by
    ext y
    by_cases he : y = x <;> simp [ht, he, hx, hu]
  unfold bornTiltWeight
  rw [hu', bornPartialContraction_union_separated _ hD _ _ hdis hsep,
    bornPartialContraction_union_separated A hD _ _ hdis hsep, div_mul_div_comm]

/-- Averaging the parent weight with the child's observable gives exactly
the child-weighted sum. No independence between history labels is assumed. -/
theorem checkerboard_detached_history (A : SiteRows G D p) (hD : D ≠ 0) (hp : p ≠ 0)
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (hf : c.freshNeighbors x = ∅)
    (H U B : Finset V) (hu : x ∈ U) (hA : partialContraction A {x} ≠ 0) :
    let d := c.fullDeletion x
    (∑ h, bornTiltWeight A H (U \ c.removed) h * d.observedErrorAt (bornDefectRows A H h) B U) =
      ∑ h, bornTiltWeight A H (U \ d.removed) h * d.observedErrorAt (bornDefectRows A H h) B U := by
  intro d
  simp_rw [checkerboard_detached_ratio A hD c x hx hf H U hu, mul_assoc]
  refine checkerboard_detached_exchange hp H x (bornTiltWeight A H {x})
    (fun h ↦ bornTiltWeight A H (U \ d.removed) h * d.observedErrorAt (bornDefectRows A H h) B U)
    ?_ ?_ ?_
  · simp only [bornTiltWeight]
    rw [← Finset.sum_div, sum_bornDefectContraction A hp, mul_div_cancel_right₀ _ hA]
  · intro h k hagree
    apply congrArg (· / partialContraction A {x})
    apply partialContraction_eq_of_rows_on
    intro v hv
    exact checkerboard_defect_agree A H h k v (fun _ ↦ hagree _ (Finset.mem_singleton.mp hv))
  · intro h k hagree
    have hdx : x ∈ d.removed := Finset.mem_insert_self x c.removed
    have he (v : V) (hv : v ∉ d.removed) :
        bornDefectRows A H h v = bornDefectRows A H k v :=
      checkerboard_defect_agree A H h k v (fun _ ↦ hagree _ (fun (hEq : v = x) ↦ hv (hEq.symm ▸ hdx)))
    have hs (W : Finset V) : d.selectedState (bornDefectRows A H h) W =
        d.selectedState (bornDefectRows A H k) W :=
      d.selectedState_congr (fun i ↦ he i.val i.property) (fun _ ↦ Iff.rfl)
    unfold bornTiltWeight Cut.observedErrorAt
    rw [hs B, hs U, partialContraction_eq_of_rows_on _ (bornDefectRows A H k)
      (U \ d.removed) (fun v hv ↦ he v (Finset.mem_sdiff.mp hv).2)]

variable [NeZero p]

/-- The weight mask can still include x even though the observable no longer does. -/
theorem checkerboard_external_tilt_integrable (hD : D ≠ 0) (hp : 1 < p)
    (d : Cut G) (H : Finset V) (h : H → Fin p) (B U T : Finset V) :
    Integrable (fun z ↦ bornTiltWeight (gaussianGraphRows z) H T h *
      d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U) (gaussianGraphLaw G D p) := by
  apply (checkerboard_observed_integrable hD d H h B U).bdd_mul
    (measurable_gaussianGraph_bornTiltWeight H T h).aestronglyMeasurable (c := (p : ℝ) ^ H.card)
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (bornTiltWeight_nonneg _ _ _ _)]
  exact bornTiltWeight_le_history_count _ _ _ _ (hz T)

/-- Exact cancellation under the actual Gaussian average, for any active
mask containing x. The denominator at x is nonzero almost surely. -/
theorem checkerboard_detached_weight (hD : D ≠ 0) (hp : 1 < p)
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (hf : c.freshNeighbors x = ∅)
    (H U B : Finset V) (hu : x ∈ U) :
    (∑ h : H → Fin p, ∫ z, bornTiltWeight (gaussianGraphRows z) H (U \ c.removed) h *
      (c.fullDeletion x).observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U
        ∂gaussianGraphLaw G D p) / (p : ℝ) ^ H.card =
    checkerboardCutMean D (c.fullDeletion x) H U B p := by
  let d := c.fullDeletion x
  let f := fun (T : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) ↦
    bornTiltWeight (gaussianGraphRows z) H T h *
      d.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U
  have hs (T : Finset V) :
      (∑ h, ∫ z, f T h z ∂gaussianGraphLaw G D p) =
      ∫ z, ∑ h, f T h z ∂gaussianGraphLaw G D p :=
    (integral_finsetSum _ (fun h _ ↦ checkerboard_external_tilt_integrable hD hp d H h B U T)).symm
  apply congrArg (· / (p : ℝ) ^ H.card)
  refine (hs (U \ c.removed)).trans (Eq.trans ?_ (hs (U \ d.removed)).symm)
  apply integral_congr_ae
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with z hz
  exact checkerboard_detached_history _ hD (NeZero.ne p) c x hx hf H U B hu (hz {x}).ne'

end PEPSProofs.ReadoutBorn
