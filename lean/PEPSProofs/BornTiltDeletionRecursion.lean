import PEPSProofs.BornTiltExterior
import PEPSProofs.ReadoutDeletionFubini

/-! Sequential integration of the three simultaneous networks in the
localization proof of `ext:prop:tilted`. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Closed legs certified by vertices outside the remaining set. A root
step can select the empty set of closed legs. -/
def BornCommonClosed (v : V) (U : Finset V) (S : Finset (IncidentEdge G v)) : Prop :=
  ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val

/-- Delete precisely the sites between the initial and final sets. -/
inductive BornTiltDeletionPlan (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Finset V → Type _
  | stop (U : Finset V) : BornTiltDeletionPlan G U U
  | step {U T : Finset V} (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v))
      (hS : BornCommonClosed v U S) (tail : BornTiltDeletionPlan G U T) :
      BornTiltDeletionPlan G (insert v U) T

namespace BornTiltDeletionPlan

def cost (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞) :
    {U T : Finset V} → BornTiltDeletionPlan G U T → ℝ≥0∞
  | _, _, .stop _ => 1
  | _, _, .step (U := U) v _ S _ tail => c v U S * cost c tail

omit [Fintype V] in
theorem final_subset_initial {U T : Finset V} (P : BornTiltDeletionPlan G U T) : T ⊆ U := by
  induction P with
  | stop _ => exact fun _ h ↦ h
  | step v _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

end BornTiltDeletionPlan

/-- The factors to be integrated together. `H` is the history in the tilt,
`K` is the history in the target contraction, and `X` limits the target
active set. The baseline has no selected physical rows. -/
def bornTiltDeletionWeight (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (X U T : Finset V) (q l : ℝ) (z : gaussianGraphSamples G D p) : ℝ≥0∞ :=
  let A := gaussianGraphRows z
  let F := partialContraction A
  let FH := partialContraction (bornDefectRows A H y)
  let FK := partialContraction (bornDefectRows A K a)
  ENNReal.ofReal ((FK (X ∩ U) / FK (X ∩ T)) ^ (-q) * ((FH U / FH T) / (F U / F T)) ^ l)

theorem bornTiltDeletionWeight_measurable (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (X U T : Finset V) (q l : ℝ) :
    Measurable (bornTiltDeletionWeight (G := G) (D := D) H K y a X U T q l) := by
  let f := measurable_gaussianGraph_partialContraction (G := G) (D := D) (p := p)
  let fH := fun P ↦ measurable_gaussianGraph_bornDefectContraction (G := G) (D := D) H P y
  let fK := fun P ↦ measurable_gaussianGraph_bornDefectContraction (G := G) (D := D) K P a
  exact (((fK (X ∩ U)).div (fK (X ∩ T))).pow_const (-q) |>.mul
    ((((fH U).div (fH T)).div ((f U).div (f T))).pow_const l)).ennreal_ofReal

private theorem bornDefectContraction_congr_on (H U : Finset V) (y : H → Fin p)
    (x z : gaussianGraphSamples G D p) (h : ∀ v ∈ U, x v = z v) :
    partialContraction (bornDefectRows (gaussianGraphRows x) H y) U =
      partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
  apply partialContraction_eq_of_rows_on
  intro v hv
  have hrow : gaussianGraphRows x v = gaussianGraphRows z v := by
    funext s i
    simp only [gaussianGraphRows, h v hv]
  funext s
  simp only [bornDefectRows, hrow]

theorem bornTiltDeletionWeight_congr (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (X U T : Finset V) (q l : ℝ) (hTU : T ⊆ U)
    (x z : gaussianGraphSamples G D p) (h : ∀ v ∈ U, x v = z v) :
    bornTiltDeletionWeight H K y a X U T q l x = bornTiltDeletionWeight H K y a X U T q l z := by
  have hBase {S : Finset V} (hS : S ⊆ U) :
      partialContraction (gaussianGraphRows x) S = partialContraction (gaussianGraphRows z) S := by
    apply partialContraction_eq_of_rows_on
    intro v hv
    funext s i
    simp only [gaussianGraphRows, h v (hS hv)]
  have hH {S : Finset V} (hS : S ⊆ U) := bornDefectContraction_congr_on H S y x z fun v hv ↦ h v (hS hv)
  have hK {S : Finset V} (hS : S ⊆ U) := bornDefectContraction_congr_on K S a x z fun v hv ↦ h v (hS hv)
  simp only [bornTiltDeletionWeight, hBase (S := U) (fun _ h ↦ h), hBase hTU,
    hH (S := U) (fun _ h ↦ h), hH hTU,
    hK (S := X ∩ U) Finset.inter_subset_right, hK (S := X ∩ T) (Finset.inter_subset_right.trans hTU)]

private theorem ratio_telescope {u s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    u / t = (u / s) * (s / t) := by field_simp

theorem bornTiltDeletionWeight_mul_ae (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U S T : Finset V) (q l : ℝ) :
    bornTiltDeletionWeight (G := G) (D := D) H K y a X U T q l =ᵐ[gaussianGraphLaw G D p]
      fun z ↦ bornTiltDeletionWeight H K y a X U S q l z * bornTiltDeletionWeight H K y a X S T q l z := by
  have hp₀ := (zero_lt_one.trans hp).ne'
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp,
    gaussianGraph_bornDefect_ae_pos (G := G) hD hp₀ H y,
    gaussianGraph_bornDefect_ae_pos (G := G) hD hp₀ K a] with z hF hH hK
  dsimp only [bornTiltDeletionWeight]
  rw [ratio_telescope (hK (X ∩ S)).ne' (hK (X ∩ T)).ne',
    ratio_telescope (hH S).ne' (hH T).ne', ratio_telescope (hF S).ne' (hF T).ne', mul_div_mul_comm,
    Real.mul_rpow (div_pos (hK _) (hK _)).le (div_pos (hK _) (hK _)).le,
    Real.mul_rpow (div_pos (div_pos (hH _) (hH _)) (div_pos (hF _) (hF _))).le
      (div_pos (div_pos (hH _) (hH _)) (div_pos (hF _) (hF _))).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos (hK _) (hK _)).le _)
      (Real.rpow_nonneg (div_pos (div_pos (hH _) (hH _)) (div_pos (hF _) (hF _))).le _))]
  congr 1
  ring

/-- Lift one conditional deletion estimate while preserving any weight
depending only on the other sites. -/
theorem gaussianGraph_weightedFresh_lintegral_le (v : V)
    (f W : gaussianGraphSamples G D p → ℝ≥0∞) (hf : Measurable f) (hW : Measurable W) (C : ℝ≥0∞)
    (hExterior : ∀ r a, W ((gaussianGraphSplit G D p v).symm (r, a)) =
      W ((gaussianGraphSplit G D p v).symm (r, 0)))
    (hC : ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ a, f ((gaussianGraphSplit G D p v).symm (r, a)) ∂gaussianGraphSiteLaw G D p v) ≤ C) :
    (∫⁻ z, W z * f z ∂gaussianGraphLaw G D p) ≤ C * ∫⁻ z, W z ∂gaussianGraphLaw G D p := by
  let e := gaussianGraphSplit G D p v
  let μ := gaussianGraphOutsideLaw G D p v
  let ν := gaussianGraphSiteLaw G D p v
  let g (r : gaussianGraphOutsideSamples G D p v) := W (e.symm (r, 0))
  have hg : Measurable g := hW.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have he := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v).symm e
  have hProd (z : gaussianGraphOutsideSamples G D p v × gaussianGraphSiteSample G D p v) :
      W (e.symm z) = g z.1 := hExterior z.1 z.2
  have hIg : (∫⁻ z, W (e.symm z) ∂μ.prod ν) = ∫⁻ r, g r ∂μ := by
    simp_rw [hProd]
    have hgm : Measurable (fun z : gaussianGraphOutsideSamples G D p v × gaussianGraphSiteSample G D p v ↦ g z.1) :=
      hg.comp measurable_fst
    rw [lintegral_prod _ hgm.aemeasurable]
    simp
  have hFun : Measurable (fun x ↦ W x * f x) := hW.mul hf
  rw [← he.lintegral_comp hFun, ← he.lintegral_comp hW, hIg]
  change (∫⁻ z, W (e.symm z) * f (e.symm z) ∂μ.prod ν) ≤ _
  simp_rw [hProd]
  exact readout_weighted_lintegral_prod_bound μ ν (f ∘ e.symm) (hf.comp e.symm.measurable) g hg C hC

/-- Multiply the conditional Gamma coefficients along the actual deletion
plan. The exterior weight is integrated only after every deletion. -/
theorem bornTiltDeletionPlan_weighted_bound (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X : Finset V) (q l : ℝ)
    (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (hStep : ∀ (v : V) (U : Finset V), v ∉ U → ∀ (S : Finset (IncidentEdge G v)),
      BornCommonClosed v U S → ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
        (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U q l
          ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤ c v U S)
    {U T : Finset V} (P : BornTiltDeletionPlan G U T)
    (W : gaussianGraphSamples G D p → ℝ≥0∞) (hW : Measurable W)
    (hExterior : ∀ z z', (∀ v ∉ U \ T, z v = z' v) → W z = W z') :
    (∫⁻ z, W z * bornTiltDeletionWeight H K y a X U T q l z ∂gaussianGraphLaw G D p) ≤
      P.cost c * ∫⁻ z, W z ∂gaussianGraphLaw G D p := by
  induction P with
  | stop U =>
    rw [BornTiltDeletionPlan.cost, one_mul]
    apply le_of_eq
    apply lintegral_congr_ae
    have hp₀ := (zero_lt_one.trans hp).ne'
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp,
      gaussianGraph_bornDefect_ae_pos (G := G) hD hp₀ H y,
      gaussianGraph_bornDefect_ae_pos (G := G) hD hp₀ K a] with z hF hH hK
    simp only [bornTiltDeletionWeight, div_self (hF U).ne', div_self (hH U).ne',
      div_self (hK (X ∩ U)).ne', div_one, Real.one_rpow, mul_one, ENNReal.ofReal_one]
  | @step U T v hv S hS P ih =>
    let μ := gaussianGraphLaw G D p
    let f := bornTiltDeletionWeight (G := G) (D := D) H K y a X (insert v U) U q l
    let W' z := W z * bornTiltDeletionWeight (G := G) (D := D) H K y a X U T q l z
    have hf : Measurable f := bornTiltDeletionWeight_measurable H K y a _ _ _ _ _
    have hW' : Measurable W' := hW.mul (bornTiltDeletionWeight_measurable H K y a _ _ _ _ _)
    have hT := P.final_subset_initial
    have hv' : v ∈ (insert v U) \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h ↦ hv (hT h)⟩
    have hW'Outside (r : gaussianGraphOutsideSamples G D p v) (f : gaussianGraphSiteSample G D p v) :
        W' ((gaussianGraphSplit G D p v).symm (r, f)) = W' ((gaussianGraphSplit G D p v).symm (r, 0)) := by
      let e := gaussianGraphSplit G D p v
      have hEq (w : V) (hw : w ≠ v) : e.symm (r, f) w = e.symm (r, 0) w :=
        (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, f) ⟨w, hw⟩).trans
          (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, 0) ⟨w, hw⟩).symm
      exact congrArg₂ (· * ·) (hExterior _ _ fun w hw ↦ hEq w (fun h ↦ hw (h.symm ▸ hv')))
        (bornTiltDeletionWeight_congr H K y a X U T q l hT _ _ fun w hw ↦ hEq w (fun h ↦ hv (h ▸ hw)))
    have hSplit : (fun z ↦ W z * bornTiltDeletionWeight H K y a X (insert v U) T q l z) =ᵐ[μ]
        fun z ↦ W' z * f z := by
      filter_upwards [bornTiltDeletionWeight_mul_ae (G := G) (D := D) hD hp H K y a X (insert v U) U T q l]
        with z hz
      rw [hz]
      dsimp only [W', f]
      ac_rfl
    have hSmall (z z' : gaussianGraphSamples G D p) (h : ∀ w ∉ U \ T, z w = z' w) : W z = W z' :=
      hExterior z z' fun w hw ↦ h w fun hw' ↦ hw ((Finset.sdiff_subset_sdiff_left T (Finset.subset_insert _ _)) hw')
    rw [lintegral_congr_ae hSplit, BornTiltDeletionPlan.cost]
    calc
      _ ≤ c v U S * ∫⁻ z, W' z ∂μ :=
        gaussianGraph_weightedFresh_lintegral_le v f W' hf hW' _ hW'Outside (hStep v U hv S hS)
      _ ≤ c v U S * (P.cost c * ∫⁻ z, W z ∂μ) := mul_le_mul_of_nonneg_left (ih hSmall) zero_le
      _ = _ := (mul_assoc _ _ _).symm

end PEPSProofs.ReadoutBorn
