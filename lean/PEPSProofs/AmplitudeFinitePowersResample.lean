import PEPSProofs.AmplitudeFinitePowersLocality
import PEPSProofs.AmplitudeFinitePowersSwitch

/-! Transfer exterior-conditioned inequalities by resampling exactly the fresh vertices under the original product law. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}
variable {P S B I : Finset V} {v : V} {k : ℕ}

def redraw (S : Finset V) (z : gaussianGraphSamples G D 1 × gaussianGraphSamples G D 1) :
    gaussianGraphSamples G D 1 := fun v ↦ if v ∈ S then z.2 v else z.1 v

theorem redraw_law (S : Finset V) :
    let μ := gaussianGraphLaw G D 1
    MeasurePreserving (redraw S) (μ.prod μ) μ := by
  intro μ
  let p := fun v ↦ v ∉ S
  let e := MeasurableEquiv.piEquivPiSubtypeProd (gaussianGraphSiteSample G D 1) p
  have he := measurePreserving_piEquivPiSubtypeProd (gaussianGraphSiteLaw G D 1) p
  have h₁ := (measurePreserving_fst.comp he).prod (measurePreserving_snd.comp he)
  have h₂ := (he.symm e).comp h₁
  convert h₂ using 1 <;> try rfl
  funext z v
  by_cases h : v ∈ S <;> simp [redraw, e, p, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piEquivPiSubtypeProd, h]

theorem mean_of_redraw (S : Finset V) {f : gaussianGraphSamples G D 1 → ℝ}
    (hf : Measurable f) {b : ℝ}
    (h : ∀ᵐ x ∂gaussianGraphLaw G D 1,
      Integrable (fun y ↦ f (redraw S (x, y))) (gaussianGraphLaw G D 1) ∧
      (∫ y, |f (redraw S (x, y))| ∂gaussianGraphLaw G D 1) ≤ b) :
    Integrable f (gaussianGraphLaw G D 1) ∧ (∫ x, |f x| ∂gaussianGraphLaw G D 1) ≤ b := by
  let μ := gaussianGraphLaw G D 1
  have hp := redraw_law (G := G) (D := D) S
  have hm : AEStronglyMeasurable (f ∘ redraw S) (μ.prod μ) := (hf.comp hp.measurable).aestronglyMeasurable
  have hi : Integrable (f ∘ redraw S) (μ.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨h.mono fun _ hx ↦ hx.1,
      (integrable_const b).mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hx.2
  refine ⟨(hp.integrable_comp hf.aestronglyMeasurable).mp hi, ?_⟩
  have hm' : AEStronglyMeasurable (fun x ↦ |f x|) ((μ.prod μ).map (redraw S)) :=
    hf.norm.aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable hm'
  rw [hp.map_eq] at he
  rw [he]
  refine (integral_prod _ hi.abs).trans_le ?_
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hi.abs.integral_prod_left (integrable_const b) (h.mono fun _ hx ↦ hx.2)

theorem partition_redraw (hd : Disjoint O S) (hb : B ⊆ S)
    (x y : gaussianGraphSamples G D 1) :
    partition (O ∪ B) (redraw S (x, y)) = filled (gaussianGraphRows x) O B y := by
  apply partial_rows
  intro a ha
  have he : a ∈ S ↔ a ∈ B := by
    rcases Finset.mem_union.mp ha with h | h
    · exact iff_of_false (Finset.disjoint_left.mp hd h) (fun hh ↦ Finset.disjoint_left.mp hd h (hb hh))
    · exact iff_of_true (hb h) h
  funext s i
  by_cases h : a ∈ B
  · simp [sampleRows, h, gaussianGraphRows, redraw, he.mpr h]
  · simp [sampleRows, h, gaussianGraphRows, redraw, mt he.mp h]

theorem partition_away (hd : Disjoint O S) (x y : gaussianGraphSamples G D 1) :
    partition O (redraw S (x, y)) = partition O x := by
  have he : sampleRows (gaussianGraphRows x) ∅ y = gaussianGraphRows x := by
    funext a
    simp [sampleRows]
  simpa [filled, he, partition] using partition_redraw hd (Finset.empty_subset S) x y

def scaledDet (O P S : Finset V) (v : V) (x : gaussianGraphSamples G D 1) :=
  (partition (O ∪ S) x * partition (P ∪ S.erase v) x -
    partition (O ∪ S.erase v) x * partition (P ∪ S) x) / (partition O x * partition P x)

theorem redraw_scaled (hd : Disjoint O S) (hp : P ⊆ O) (v : V)
    (x y : gaussianGraphSamples G D 1) :
    scaledDet O P S v (redraw S (x, y)) =
      localDet (gaussianGraphRows x) (gaussianGraphRows x) O P S v y /
        (partition O x * partition P x) := by
  have hu := hd.mono_left hp
  rw [scaledDet, partition_away hd, partition_away hu,
    partition_redraw hd (Finset.Subset.refl S), partition_redraw hu (Finset.Subset.refl S),
    partition_redraw hd (Finset.erase_subset v S), partition_redraw hu (Finset.erase_subset v S)]
  rfl

theorem scaled_measurable (O P S : Finset V) (v : V) :
    Measurable (scaledDet O P S v : gaussianGraphSamples G D 1 → ℝ) := by
  have hm := measurable_gaussianGraph_partialContraction (G := G) (D := D) (p := 1)
  exact (((hm _).mul (hm _)).sub ((hm _).mul (hm _))).div ((hm _).mul (hm _))

theorem LocalBarrier.scaled_mean [NeZero D] (h : LocalBarrier G O S v (2 * k)) (hp : P ⊆ O)
    (hd : Disjoint O S) :
    let μ := gaussianGraphLaw G D 1
    Integrable (scaledDet O P S v) μ ∧
      (∫ x, |scaledDet O P S v x| ∂μ) ≤ 4 ^ S.card * (D : ℝ)⁻¹ ^ k := by
  intro μ
  apply mean_of_redraw S (scaled_measurable _ _ _ _)
  filter_upwards [partition_positive O, partition_positive P] with x hx hy
  have hn := mul_pos hx hy
  obtain ⟨hi, he⟩ := h.det_mean hp hd (gaussianGraphRows x) (gaussianGraphRows x)
  simp_rw [redraw_scaled hd hp]
  refine ⟨hi.div_const _, ?_⟩
  simp_rw [abs_div, abs_of_pos hn, integral_div]
  rw [div_le_iff₀ hn, mul_assoc]
  exact he

end PEPSProofs.AmplitudeFinitePowers
