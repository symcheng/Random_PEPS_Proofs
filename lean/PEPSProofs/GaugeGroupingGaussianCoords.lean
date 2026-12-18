import PEPSProofs.GaugeGroupingGaussianRects
import QICLean.Probability.ComplexGaussian.Basic

/-! Relabel the same Gaussian coordinates between QICLean arrays and independent rectangles. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian Set
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

private theorem measurePreserving_uncurry {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (ν : J → Measure X) [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (MeasurableEquiv.curry I J X).symm
      (Measure.pi fun _ : I ↦ Measure.pi ν) (Measure.pi fun k : I × J ↦ ν k.2) := by
  refine ⟨(MeasurableEquiv.curry I J X).symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have h : (MeasurableEquiv.curry I J X).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i ↦ univ.pi (fun j ↦ s (i, j))) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, MeasurableEquiv.curry_symm_apply,
      Prod.forall, Function.uncurry_apply_pair]
  rw [h, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

/-- Uncurry each real pair in the order expected by QICLean's complex Gaussian input. -/
def pairSample {I : Type*} [Fintype I] (x : I → ℝ × ℝ) : Sample I :=
  WithLp.toLp 2 (fun ij ↦ if ij.2 = 0 then (x ij.1).1 else (x ij.1).2)

theorem pairSample_coordinate {I : Type*} [Fintype I] (x : I → ℝ × ℝ) (i : I) :
    coordinate i (pairSample x) = pairComplex (x i) / (√2 : ℝ) := by
  rw [coordinate_apply]
  simp only [pairSample, WithLp.ofLp_toLp, ite_true, one_ne_zero]
  congr 1
  apply Complex.ext <;> simp [pairComplex, Complex.mul_re, Complex.mul_im]

/-- The independent real pairs and the canonical circular Gaussian arrays have the same law. -/
theorem pairSample_measurePreserving {I : Type*} [Fintype I] :
    MeasurePreserving (pairSample : (I → ℝ × ℝ) → Sample I) (rectanglePairLaw I) (law I) := by
  let ν := fun _ : Fin 2 ↦ gaussianReal 0 1
  have hpair := measurePreserving_pi (fun _ : I ↦ (ν 0).prod (ν 1))
    (fun _ : I ↦ Measure.pi ν) (f := fun _ ↦ (MeasurableEquiv.piFinTwo fun _ ↦ ℝ).symm)
    (fun _ ↦ (measurePreserving_piFinTwo ν).symm _)
  have hflat := (measurePreserving_uncurry (I := I) ν).comp hpair
  have hlp : MeasurePreserving (WithLp.toLp 2 : (I × Fin 2 → ℝ) → Sample I)
      (Measure.pi fun _ : I × Fin 2 ↦ gaussianReal 0 1) (law I) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  convert hlp.comp hflat using 1
  · funext x
    ext ⟨i, j⟩
    fin_cases j <;> rfl
  · rfl

theorem gaussianRealPairs_measurePreserving {I : Type*} [Fintype I] :
    MeasurePreserving (fun g : Sample I ↦ fun i ↦ (g (i,0), g (i,1)))
      (law I) (rectanglePairLaw I) := by
  have hm : Measurable (fun g : Sample I ↦ fun i ↦ (g (i,0), g (i,1))) :=
    measurable_pi_iff.mpr fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) (i,0)).measurable).prodMk
        (PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) (i,1)).measurable
  refine ⟨hm, ?_⟩
  rw [← pairSample_measurePreserving.map_eq, Measure.map_map hm pairSample_measurePreserving.measurable]
  have he : (fun g : Sample I ↦ fun i ↦ (g (i,0), g (i,1))) ∘ pairSample = id := by
    funext x i
    rfl
  rw [he, Measure.map_id]

private theorem measurePreserving_piEmbedding {I K X : Type*} [Fintype I] [Fintype K]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (e : I ↪ K) :
    MeasurePreserving (fun x : K → X ↦ fun i ↦ x (e i))
      (Measure.pi fun _ : K ↦ μ) (Measure.pi fun _ : I ↦ μ) := by
  classical
  let p (k : K) := k ∈ range e
  let e' : I ≃ Subtype p := Equiv.ofInjective e e.injective
  let _ : Fintype (Subtype p) := Subtype.fintype p
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : K ↦ μ) p
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Subtype p ↦ μ).prod (Measure.pi fun _ : {k : K // ¬p k} ↦ μ))
      (Measure.pi fun _ : Subtype p ↦ μ) := measurePreserving_fst
  have hrelabel := (measurePreserving_piCongrLeft (fun _ : Subtype p ↦ μ) e').symm _
  exact hrelabel.comp (hfst.comp hsplit)

/-- Disjoint entry rectangles of a canonical complex Gaussian array have the independent
rectangle law. The packing map may leave any set of unused entries. -/
theorem packedGaussianPairs_measurePreserving {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (pack : (J × I) ↪ K) :
    MeasurePreserving (fun g : Sample K ↦ fun j i ↦ (g (pack (j,i),0), g (pack (j,i),1)))
      (law K) (Measure.pi fun _ : J ↦ rectanglePairLaw I) := by
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hpack := measurePreserving_piEmbedding μ pack
  have hgroup := (measurePreserving_uncurry (I := J) (fun _ : I ↦ μ)).symm _
  exact hgroup.comp (hpack.comp gaussianRealPairs_measurePreserving)

private theorem pairComplex_gaussianPair {K : Type*} [Fintype K] (g : Sample K) (k : K) :
    pairComplex (g (k,0), g (k,1)) / (√2 : ℝ) = coordinate k g := by
  rw [coordinate_apply]
  congr 1
  apply Complex.ext <;> simp [pairComplex, Complex.mul_re, Complex.mul_im]

/-- The good-event bound for any disjoint packing of entries in the canonical circular Gaussian
array, including all entries of a disjoint packing of equal rectangles. -/
theorem packedGaussianRectangles_lower_tail {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (pack : (J × I) ↪ K) (reference : J → I → ℂ) (u : ℝ)
    (ha : ∀ j i, ‖reference j i‖ ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    (law K).real {g | (∑ j, goodIndicator
      {z : Sample K | ∀ i, ‖coordinate (pack (j,i)) z - reference j i‖ ≤ u} g) ≤
        (u ^ 2 / 100) ^ Fintype.card I * Fintype.card J / 2} ≤
      Real.exp (-((u ^ 2 / 100) ^ Fintype.card I * Fintype.card J) / 8) := by
  let f (g : Sample K) (j : J) (i : I) := (g (pack (j,i),0), g (pack (j,i),1))
  let A := gaussianGoodRectangleEvent reference u
  let q := (u ^ 2 / 100) ^ Fintype.card I * Fintype.card J / 2
  let tail : Set (J → I → ℝ × ℝ) := {x | (∑ j, goodIndicator (A j) x) ≤ q}
  have hA (j : J) : MeasurableSet (A j) :=
    (measurable_gaussianGoodRectangle (reference j) u).preimage (measurable_pi_apply j)
  have hmeas : MeasurableSet tail :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ (measurable_const.indicator (hA j)))
      measurable_const
  have hmp : MeasurePreserving f (law K) (Measure.pi fun _ : J ↦ rectanglePairLaw I) :=
    packedGaussianPairs_measurePreserving pack
  have hpre (j : J) : f ⁻¹' A j =
      {z : Sample K | ∀ i, ‖coordinate (pack (j,i)) z - reference j i‖ ≤ u} := by
    ext z
    simp [f, A, gaussianGoodRectangleEvent, gaussianGoodRectangle, Set.mem_pi,
      pairComplex_gaussianPair]
  have htail : f ⁻¹' tail = {g | (∑ j, goodIndicator
      {z : Sample K | ∀ i, ‖coordinate (pack (j,i)) z - reference j i‖ ≤ u} g) ≤ q} := by
    ext g
    change (∑ j, goodIndicator (A j) (f g)) ≤ q ↔ _
    have hterm (j : J) :
        goodIndicator (A j) (f g) = goodIndicator (f ⁻¹' A j) g := by
      classical
      by_cases h : f g ∈ A j <;> simp [goodIndicator, h]
    simp_rw [hterm, hpre, mem_ofPred_eq]
  rw [← htail]
  unfold Measure.real
  rw [hmp.measure_preimage hmeas.nullMeasurableSet]
  exact gaussianGoodRectangles_lower_tail reference u ha hu hu₁

end PEPSProofs.GaugeGrouping
