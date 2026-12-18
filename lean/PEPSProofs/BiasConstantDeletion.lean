import PEPSProofs.BiasConstantBackground
import PEPSProofs.BiasConstantFractional
import PEPSProofs.FreshSiteIntegral

/-! Integrating out the deleted sites in `bias:eq:meandeletion`, at q = 3/2. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] {μ : ℂ} {σ : ℝ}

abbrev Site := Fin 2 × TorusLegs (Fin 2)

theorem meanBackground_nonneg (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2)
    (A : Finset (TorusVertex L L)) : 0 ≤ meanBackground μ σ x A := by
  exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
    (by positivity)) (by positivity)

theorem meanBackground_update (μ : ℂ) (σ : ℝ) (x : nativeTorusSamples L 2 2)
    (A : Finset (TorusVertex L L)) (v : TorusVertex L L) (hv : v ∉ A) (y : Sample Site) :
    meanBackground μ σ (Function.update x v y) A = meanBackground μ σ x A := by
  have h : fill (sampleRows μ σ (Function.update x v y)) A = fill (sampleRows μ σ x) A := by
    funext w s i
    by_cases hw : w = v
    · simp [fill, hw, hv]
    · simp [fill, sampleRows, nativeTorusGaussianRows, hw]
  unfold meanBackground normalized
  rw [h]

def deletionPower (μ : ℂ) (σ : ℝ) (W A : Finset (TorusVertex L L))
    (x : nativeTorusSamples L 2 2) : ℝ :=
  (meanBackground μ σ x W / meanBackground μ σ x A) ^ (3 / 2 : ℝ)

theorem measurable_deletionPower (μ : ℂ) (σ : ℝ) (W A : Finset (TorusVertex L L)) :
    Measurable (deletionPower μ σ W A) :=
  ((measurable_meanBackground μ σ W).div (measurable_meanBackground μ σ A)).pow_const _

theorem deletionPower_nonneg (μ : ℂ) (σ : ℝ) (W A : Finset (TorusVertex L L))
    (x : nativeTorusSamples L 2 2) : 0 ≤ deletionPower μ σ W A x :=
  Real.rpow_nonneg (div_nonneg (meanBackground_nonneg ..) (meanBackground_nonneg ..)) _

/-- Resampling the row at one vertex preserves the original iid product law. -/
theorem update_preserving (v : TorusVertex L L) :
    MeasurePreserving (fun p : nativeTorusSamples L 2 2 × Sample Site ↦
      Function.update p.1 v p.2) ((nativeTorusLaw L 2 2).prod (law Site))
      (nativeTorusLaw L 2 2) := by
  let e := splitFreshVertex (A := fun _ ↦ Sample Site) v
  have hs := splitFreshVertex_measurePreserving (fun _ ↦ law Site) v
  have hh := (hs.symm e).comp ((measurePreserving_fst.comp hs).prod
    (MeasurePreserving.id (law Site)))
  convert hh using 1 <;> try rfl
  funext p w
  change Function.update p.1 v p.2 w = e.symm ((e p.1).1, p.2) w
  by_cases hw : w = v
  · subst w
    rw [Function.update_self, splitFreshVertex_symm_root]
  · rw [Function.update_of_ne hw]
    exact (splitFreshVertex_symm_off_root (A := fun _ ↦ Sample Site) v
      ((e p.1).1, p.2) ⟨w, hw⟩).symm

/-- Uniform over the exterior, whenever the deleted norm is positive. -/
def SingleDeletion (L : ℕ) [NeZero L] (μ : ℂ) (σ : ℝ) : Prop :=
  ∀ (A : Finset (TorusVertex L L)) (v : TorusVertex L L), v ∉ A →
    ∀ x : nativeTorusSamples L 2 2, 0 < meanBackground μ σ x A →
      let g := fun y : Sample Site ↦ deletionPower μ σ A (insert v A) (Function.update x v y)
      Integrable g (law Site) ∧ (∫ y, g y ∂law Site) ≤ 1.368

private theorem deletionPower_step {W A : Finset (TorusVertex L L)} {v : TorusVertex L L}
    (hw : W ⊆ A) (hv : v ∉ A) (x : nativeTorusSamples L 2 2)
    (hx : 0 < meanBackground μ σ x A) (y : Sample Site) :
    deletionPower μ σ W (insert v A) (Function.update x v y) =
      deletionPower μ σ W A x * deletionPower μ σ A (insert v A) (Function.update x v y) := by
  unfold deletionPower
  rw [meanBackground_update μ σ x W v (fun h ↦ hv (hw h)), meanBackground_update μ σ x A v hv,
    ← Real.mul_rpow (div_nonneg (meanBackground_nonneg ..) hx.le)
      (div_nonneg hx.le (meanBackground_nonneg ..)),
    div_mul_div_cancel₀ hx.ne']

private theorem integrate_insert (hμ : μ ≠ 0) (hσ : 0 < σ) (hs : SingleDeletion L μ σ)
    {W A : Finset (TorusVertex L L)} {v : TorusVertex L L} (hw : W ⊆ A) (hv : v ∉ A)
    (hprev : Integrable (deletionPower μ σ W A) (nativeTorusLaw L 2 2)) :
    Integrable (deletionPower μ σ W (insert v A)) (nativeTorusLaw L 2 2) ∧
      (∫ x, deletionPower μ σ W (insert v A) x ∂nativeTorusLaw L 2 2) ≤
        (∫ x, deletionPower μ σ W A x ∂nativeTorusLaw L 2 2) * 1.368 := by
  let ν := nativeTorusLaw L 2 2
  let g := deletionPower μ σ W (insert v A)
  let u := fun p : nativeTorusSamples L 2 2 × Sample Site ↦ Function.update p.1 v p.2
  have hu : MeasurePreserving u (ν.prod (law Site)) ν := update_preserving v
  have hg : Measurable g := measurable_deletionPower ..
  have hbound := integral_fresh_site_bound ν (law Site) (error := g ∘ u)
    (hg.comp hu.measurable).aestronglyMeasurable (fun _ ↦ deletionPower_nonneg ..)
    (hprev.mul_const 1.368) (by
      filter_upwards [meanBackground_ae_pos hμ hσ] with x hx
      obtain ⟨hi, he⟩ := hs A v hv x (hx A)
      simp only [Function.comp_apply, g, u, deletionPower_step hw hv x (hx A)]
      refine ⟨hi.const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left he (deletionPower_nonneg ..))
  refine ⟨(hu.integrable_comp hg.aestronglyMeasurable).mp hbound.1, ?_⟩
  have heq : (∫ p, g (u p) ∂ν.prod (law Site)) = ∫ x, g x ∂ν := by
    rw [← integral_map hu.measurable.aemeasurable hg.aestronglyMeasurable, hu.map_eq]
  exact heq.ge.trans (hbound.2.trans_eq (integral_mul_const _ _))

/-- The integrated deletion estimate needed by the two directed ratios.
Each fresh vertex contributes one factor 1.368. -/
theorem deletionMoment_of_single (hμ : μ ≠ 0) (hσ : 0 < σ) (hs : SingleDeletion L μ σ) :
    DeletionMoment (nativeTorusLaw L 2 2) (meanBackground μ σ) := by
  intro W A hw
  have aux (B : Finset (TorusVertex L L)) (hB : Disjoint B W) :
      Integrable (deletionPower μ σ W (W ∪ B)) (nativeTorusLaw L 2 2) ∧
        (∫ x, deletionPower μ σ W (W ∪ B) x ∂nativeTorusLaw L 2 2) ≤ 1.368 ^ B.card := by
    induction B using Finset.induction_on with
    | empty =>
      have he : deletionPower μ σ W W =ᵐ[nativeTorusLaw L 2 2] fun _ ↦ (1 : ℝ) := by
        filter_upwards [meanBackground_ae_pos hμ hσ] with x hx
        simp only [deletionPower, div_self (hx W).ne', Real.one_rpow]
      rw [Finset.union_empty]
      exact ⟨(integrable_const _).congr he.symm, by rw [integral_congr_ae he]; simp⟩
    | @insert v B hv ih =>
      rw [Finset.disjoint_insert_left] at hB
      have hnot : v ∉ W ∪ B := by simp [hv, hB.1]
      obtain ⟨hi, he⟩ := ih hB.2
      obtain ⟨hi', he'⟩ := integrate_insert hμ hσ hs Finset.subset_union_left hnot hi
      rw [Finset.union_insert, Finset.card_insert_of_notMem hv, pow_succ]
      exact ⟨hi', he'.trans (mul_le_mul_of_nonneg_right he (by norm_num))⟩
  have h := aux (A \ W) (Finset.disjoint_left.mpr fun _ ha ↦ (Finset.mem_sdiff.mp ha).2)
  rw [Finset.union_sdiff_of_subset hw] at h
  exact h

end PEPSProofs.BiasConstant
