import PEPSProofs.SignedLocalProductTail
import Mathlib.Data.Finset.Sort
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Indicator-based selection of the first good tubes in
`thm:signedlocalproducts` and assembly of measure-preserving maps
on the events that specify the indicators. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory

variable {Ω : Type*} {M t : ℕ}

/-- The goodness indicators determine this set of candidate indices. -/
noncomputable def goodIndices (good : Fin M → Set Ω) (ω : Ω) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i ↦ ω ∈ good i

@[simp] theorem mem_goodIndices (good : Fin M → Set Ω) (ω : Ω) (i : Fin M) :
    i ∈ goodIndices good ω ↔ ω ∈ good i := by
  simp [goodIndices]

theorem measurable_goodIndices [MeasurableSpace Ω] {good : Fin M → Set Ω}
    (hmeas : ∀ i, MeasurableSet (good i)) : Measurable (goodIndices good) := by
  refine measurable_finset_iff.mpr fun i ↦ measurableSet_setOfPred.mp ?_
  simpa only [mem_goodIndices, Set.ofPred_mem_eq] using hmeas i

theorem card_goodIndices (good : Fin M → Set Ω) (ω : Ω) :
    ((goodIndices good ω).card : ℝ) = goodTubeCount good ω := by
  classical
  simp only [goodIndices, Finset.natCast_card_filter, goodTubeCount, Finset.sum_apply,
    Set.indicator_apply]

/-- Take the first `t` good indices in increasing order, using the indicators alone. -/
def firstGood (mask : Finset (Fin M)) (h : t ≤ mask.card) : Fin t ↪ Fin M :=
  (mask.orderEmbOfCardLe h).toEmbedding

theorem firstGood_mem (mask : Finset (Fin M)) (h : t ≤ mask.card) (i : Fin t) :
    firstGood mask h i ∈ mask := by
  exact mask.orderEmbOfCardLe_mem h i

theorem firstGood_strictMono (mask : Finset (Fin M)) (h : t ≤ mask.card) :
    StrictMono (firstGood mask h) := by
  exact (mask.orderEmbOfCardLe h).strictMono

/-- Each branch preserves the law and its own selection event in both directions.
Consequently the map chosen by the observed indicators also preserves the law. -/
theorem measurePreserving_select {I : Type*} [MeasurableSpace Ω] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {μ : Measure Ω}
    (s : Ω → I) (hs : Measurable s) (F : I → Ω → Ω)
    (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (hinv : ∀ i ω, s (F i ω) = i ↔ s ω = i) :
    MeasurePreserving (fun ω ↦ F (s ω) ω) μ μ := by
  have hm : Measurable (fun p : I × Ω ↦ F p.1 p.2) :=
    measurable_from_prod_countable_right fun i ↦ (hF i).measurable
  have hsel : Measurable (fun ω ↦ F (s ω) ω) := hm.comp (hs.prodMk measurable_id)
  have hfiber (i : I) : MeasurableSet (s ⁻¹' {i}) := hs (measurableSet_singleton i)
  have hpart (A : Set Ω) : μ A = ∑ i, μ (s ⁻¹' {i} ∩ A) := by
    simpa only [Measure.restrict_apply (hfiber _), Finset.coe_univ, Set.preimage_univ,
      Measure.restrict_apply_univ] using
      (sum_measure_preimage_singleton (μ := μ.restrict A) Finset.univ
        (f := s) (fun i _ ↦ hfiber i)).symm
  refine ⟨hsel, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hsel hA, hpart, hpart A]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : s ⁻¹' {i} ∩ (fun ω ↦ F (s ω) ω) ⁻¹' A = F i ⁻¹' (s ⁻¹' {i} ∩ A) := by
    ext ω
    change s ω = i ∧ F (s ω) ω ∈ A ↔ s (F i ω) = i ∧ F i ω ∈ A
    rw [hinv]
    exact and_congr_right fun he ↦ by rw [he]
  rw [hpre]
  exact (hF i).measure_preimage ((hfiber i).inter hA).nullMeasurableSet

end PEPSProofs.SignedLocalProduct
