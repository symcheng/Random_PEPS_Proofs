import PEPSProofs.ReadoutDeletionCavity

/-! The full inverse fourth moment is obtained by deleting one fresh
tensor at a time. Each remaining ratio only uses surviving active sites. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

inductive NativeDeletionPlan (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    Finset V → Finset V → Type _
  | stop (U : Finset V) : NativeDeletionPlan G D U U
  | step {U T : Finset V} (v : V) (hv : v ∉ U)
      (S : Finset (IncidentEdge G v)) (hd : 4 < D ^ S.card)
      (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val)
      (tail : NativeDeletionPlan G D U T) : NativeDeletionPlan G D (insert v U) T

namespace NativeDeletionPlan

def cost (h : V → Option (Fin 2)) : {U T : Finset V} → NativeDeletionPlan G D U T → ℝ≥0∞
  | _, _, .stop _ => 1
  | _, _, .step v _ S _ _ tail => deletionCavityCost h v S D * cost h tail

omit [Fintype V] in
theorem final_subset_initial {U T : Finset V} (plan : NativeDeletionPlan G D U T) : T ⊆ U := by
  induction plan with
  | stop _ => exact fun _ h ↦ h
  | step v _ _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

end NativeDeletionPlan

def deletionReciprocal (q : ℝ) (h : V → Option (Fin 2)) (U T : Finset V)
    (x : gaussianGraphSamples G D 2) : ℝ≥0∞ :=
  seedInverseFourth (deletionContraction q h U x / deletionContraction q h T x)

theorem deletionReciprocal_measurable (q : ℝ) (h : V → Option (Fin 2)) (U T : Finset V) :
    Measurable (deletionReciprocal (G := G) (D := D) q h U T) :=
  seedInverseFourth_measurable.comp ((deletionContraction_measurable _ _ _).div
    (deletionContraction_measurable _ _ _))

def deletionExteriorWeight (D : ℕ) (T : Finset V) (W : gaussianGraphSamples G D 2 → ℝ≥0∞) : Prop :=
  ∀ x y, (∀ v ∉ T, x v = y v) → W x = W y

theorem deletionExteriorWeight_mono {A B : Finset V} (hAB : A ⊆ B)
    {W : gaussianGraphSamples G D 2 → ℝ≥0∞} (h : deletionExteriorWeight D B W) :
    deletionExteriorWeight D A W := fun x y hxy ↦ h x y (fun _ hv ↦ hxy _ (fun ha ↦ hv (hAB ha)))

theorem deletionReciprocal_mul_ae {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (U T W : Finset V) :
    deletionReciprocal q h U W =ᵐ[gaussianGraphLaw G D 2]
      (fun x ↦ deletionReciprocal q h U T x * deletionReciprocal q h T W x) := by
  filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD] with x hp
  have hpos (L : Finset V) : 0 < deletionContraction q h L x := hp h L
  have hf : deletionContraction q h U x / deletionContraction q h W x =
      (deletionContraction q h U x / deletionContraction q h T x) *
        (deletionContraction q h T x / deletionContraction q h W x) := by field_simp [(hpos T).ne', (hpos W).ne']
  simp only [deletionReciprocal, hf, seedInverseFourth_mul_of_pos
    (div_pos (hpos U) (hpos T)) (div_pos (hpos T) (hpos W))]

/-- A sequential conditional deletion estimate, with the total exterior
weight carried through the integration unchanged. -/
theorem nativeDeletionPlan_weighted_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) {U T : Finset V} (plan : NativeDeletionPlan G D U T)
    (W : gaussianGraphSamples G D 2 → ℝ≥0∞) (hW : Measurable W)
    (hExterior : deletionExteriorWeight D (U \ T) W) :
    (∫⁻ x, W x * deletionReciprocal q h U T x ∂gaussianGraphLaw G D 2) ≤
      plan.cost h * ∫⁻ x, W x ∂gaussianGraphLaw G D 2 := by
  induction plan with
  | stop U =>
      rw [NativeDeletionPlan.cost, one_mul]
      apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD] with x hp
      have hx : deletionContraction q h U x ≠ 0 := (hp _ _).ne'
      simp only [deletionReciprocal, div_self hx, seedInverseFourth, ENNReal.ofReal_one, inv_one, one_pow, mul_one]
  | @step U T v hv S hd hS tail ih =>
      let μ := gaussianGraphLaw G D 2
      let W' x := W x * deletionReciprocal q h U T x
      have hW' : Measurable W' := hW.mul (deletionReciprocal_measurable _ _ _ _)
      have hT := tail.final_subset_initial
      have hpV : v ∈ (insert v U) \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hvT ↦ hv (hT hvT)⟩
      have hW'Outside (r : gaussianGraphOutsideSamples G D 2 v) (a : gaussianGraphSiteSample G D 2 v) :
          W' ((gaussianGraphSplit G D 2 v).symm (r, a)) =
            W' ((gaussianGraphSplit G D 2 v).symm (r, 0)) := by
        let e := gaussianGraphSplit G D 2 v
        have heq (w : V) (hw : w ≠ v) : e.symm (r, a) w = e.symm (r, 0) w :=
          (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, a) ⟨w, hw⟩).trans
            (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, 0) ⟨w, hw⟩).symm
        have hWa : W (e.symm (r, a)) = W (e.symm (r, 0)) :=
          hExterior _ _ fun w hw ↦ heq w (fun he ↦ hw (he.symm ▸ hpV))
        have hU : deletionContraction q h U (e.symm (r, a)) = deletionContraction q h U (e.symm (r, 0)) :=
          deletionContraction_congr _ _ _ fun w hw ↦ heq w (fun he ↦ hv (he ▸ hw))
        have hT' : deletionContraction q h T (e.symm (r, a)) = deletionContraction q h T (e.symm (r, 0)) :=
          deletionContraction_congr _ _ _ fun w hw ↦ heq w (fun he ↦ hv (hT (he ▸ hw)))
        simp only [W', deletionReciprocal, ← show e = gaussianGraphSplit G D 2 v from rfl, hWa, hU, hT']
      have hSmall : deletionExteriorWeight D (U \ T) W :=
        deletionExteriorWeight_mono (Finset.sdiff_subset_sdiff_left T (Finset.subset_insert _ _)) hExterior
      have hSplit :
          (fun x ↦ W x * deletionReciprocal q h (insert v U) T x) =ᵐ[μ]
            (fun x ↦ W' x * deletionReciprocal q h (insert v U) U x) := by
        filter_upwards [deletionReciprocal_mul_ae hq hq₁ hD h (insert v U) U T] with x hx
        rw [hx]
        simp only [W']
        ac_rfl
      rw [lintegral_congr_ae hSplit, NativeDeletionPlan.cost]
      calc
        _ ≤ deletionCavityCost h v S D * ∫⁻ x, W' x ∂μ :=
          deletionCavity_weighted_bound hq hq₁ hD h U v hv S hd hS W' hW' hW'Outside
        _ ≤ deletionCavityCost h v S D * (tail.cost h * ∫⁻ x, W x ∂μ) :=
          mul_le_mul_of_nonneg_left (ih hSmall) zero_le
        _ = _ := (mul_assoc _ _ _).symm

end PEPSProofs.ReadoutBorn
