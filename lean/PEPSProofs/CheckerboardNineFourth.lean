import PEPSProofs.CheckerboardNineClosed
import PEPSProofs.ReadoutDeletionSeedWeight

/-! Composition of exterior-weighted fourth moments and the two different starts of a square. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

/-- Delete W \ R after the sites in R. The multiplier may depend on all other sites. -/
def Fourth (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (H : Finset V) (y : H → Fin 2) (B R W : Finset V) (k : ℝ≥0∞) : Prop :=
  ∀ (E : gaussianGraphSamples G D 2 → ℝ≥0∞), Measurable E → deletionExteriorWeight D (W \ R) E →
    (∫⁻ z, E z * factor H y B (Finset.univ \ R) (Finset.univ \ W) 4 z ∂gaussianGraphLaw G D 2) ≤
      k * ∫⁻ z, E z ∂gaussianGraphLaw G D 2

variable {H : Finset V} {y : H → Fin 2} {B R T W : Finset V} {k l : ℝ≥0∞}

theorem Fourth.append (hD : D ≠ 0) (hr : R ⊆ T) (ht : T ⊆ W)
    (h₁ : Fourth G D H y B R T k) (h₂ : Fourth G D H y B T W l) :
    Fourth G D H y B R W (k * l) := by
  intro E hE he
  let X := Finset.univ \ R
  let Y := Finset.univ \ T
  let Z := Finset.univ \ W
  let F z := E z * factor H y B Y Z 4 z
  have hf : Measurable F := hE.mul (bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _)
  have hF : deletionExteriorWeight D (T \ R) F := by
    intro x z hx
    exact congrArg₂ (· * ·) (he x z (fun v hv ↦ hx v
      (fun h ↦ hv (Finset.sdiff_subset_sdiff_left _ ht h))))
      (bornTiltDeletionWeight_congr H H y y B Y Z 4 0 (Finset.sdiff_subset_sdiff_right _ ht)
        x z fun v hv ↦ hx v (fun h ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp h).1))
  have hE' : deletionExteriorWeight D (W \ T) E := fun x z hx ↦ he x z fun v hv ↦
    hx v (fun h ↦ hv (Finset.sdiff_subset_sdiff_right _ hr h))
  rw [mul_assoc]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    ((h₁ F hf hF).trans (mul_le_mul' le_rfl (h₂ E hE hE')))
  filter_upwards [bornTiltDeletionWeight_mul_ae (G := G) hD (by decide) H H y y B X Y Z 4 0]
    with z hz
  change E z * bornTiltDeletionWeight H H y y B X Z 4 0 z = F z * factor H y B X Y 4 z
  rw [hz, mul_comm (bornTiltDeletionWeight _ _ _ _ _ X Y _ _ z), ← mul_assoc]
  rfl

theorem fourth_contacts (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (hr : R ⊆ W) (h : ∀ v ∈ W \ R, 0 < supportDegree G R v) :
    Fourth G D H y B R W (4 ^ (W \ R).card) := by
  intro E hE he
  have hb (n : ℕ) (hn : 9 ≤ n) : bornGammaMeanMoment n (-4) ≤ 4 := by
    refine (CheckerboardDirect.fourth_le (by decide : 4 < 9) hn).trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 4)]
    exact ENNReal.ofReal_le_ofReal (by norm_num [inverseFourth])
  have hq := contacts hD H y B (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) le_rfl (fun n hn ↦ hb n (by omega))
    (fun n hn ↦ by simpa using hb n hn) R W hr h E hE he
  simpa using hq

theorem fourth_inactive (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (v : V) (hv : v ∉ B) : Fourth G D H y B ∅ {v} 1 := by
  intro E _ _
  have he : B ∩ (Finset.univ \ {v}) = B := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial, fun hw ↦ hv (hw ▸ h)⟩⟩
  rw [one_mul]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) hD (by decide) H y] with z hz
  rw [CheckerboardDirect.factor_eq]
  simp [he, div_self (hz B).ne']

theorem trace_le (U T : Finset V) (z : gaussianGraphSamples G D 2) :
    factor ∅ (fun _ ↦ (0 : Fin 2)) Finset.univ U T 4 z ≤
      deletionReciprocal 0 (fun _ ↦ none) U T z := by
  have he : bornDefectRows (gaussianGraphRows z) ∅ (fun _ ↦ (0 : Fin 2)) =
      gaussianGraphRows z := by
    funext v i
    simp [bornDefectRows]
  have hn := div_nonneg (partialContraction_nonneg (gaussianGraphRows z) U)
    (partialContraction_nonneg (gaussianGraphRows z) T)
  rw [CheckerboardDirect.factor_eq, deletionReciprocal, deletionContraction,
    deletionContraction, contraction_empty_history, contraction_empty_history,
    he, Finset.univ_inter, Finset.univ_inter, Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat,
    ENNReal.ofReal_pow (inv_nonneg.mpr hn), seedInverseFourth]
  exact pow_le_pow_left₀ zero_le ENNReal.ofReal_inv_le 4

theorem fourth_path (hD : 9 ≤ D) (P : SeedGraphPath (G := G)) :
    Fourth G D ∅ (fun _ ↦ 0) Finset.univ ∅ P.sites (nativePathConditionalCost D) := by
  cases D with
  | zero => omega
  | succ d =>
    intro E hE he
    rw [Finset.sdiff_empty] at he ⊢
    refine le_trans ?_ (nativeSeed_weighted_bound P 0 d Finset.univ (Finset.subset_univ _) E hE he)
    exact lintegral_mono fun z ↦ mul_le_mul' le_rfl (trace_le _ _ z)

theorem fourth_single (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    {v w : V} (hv : v ∉ R) (hw : w ∈ R) (ha : G.Adj v w) :
    Fourth G D H y B R (insert v R) 4 := by
  have he : insert v R \ R = {v} := by rw [Finset.insert_sdiff_of_notMem _ hv]; simp
  have hp : ∀ u ∈ insert v R \ R, 0 < supportDegree G R u := by
    rw [he]
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst u
    rw [CheckerboardPlan.degree_contacts]
    exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr ha, hw⟩⟩
  simpa only [he, Finset.card_singleton, pow_one] using
    fourth_contacts hD H y B (Finset.subset_insert _ _) hp

end PEPSProofs.ReadoutBorn.CheckerboardNine
