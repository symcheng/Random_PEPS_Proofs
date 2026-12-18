import PEPSProofs.AmplitudeFinitePowersPinCost
import PEPSProofs.AmplitudeFinitePowersResponse

/-! Separate the root from the fixed exterior before taking absolute values in the Gaussian integral. -/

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

def IsolatedBy (G : SimpleGraph V) (O B I : Finset V) : Prop :=
  Disjoint I O ∧ ∀ a ∈ B ∩ I, ∀ b ∈ O ∪ (B \ I), ¬G.Adj a b

def LocalBarrier (G : SimpleGraph V) [DecidableRel G.Adj] (O S : Finset V) (v : V) (k : ℕ) : Prop :=
  ∀ B ⊆ S, (freeCut G O B).card < k → ∃ I, v ∈ I ∧ IsolatedBy G O B I

omit [Fintype V] [DecidableRel G.Adj] in
theorem IsolatedBy.mono (hi : IsolatedBy G O B I) (hp : P ⊆ O) (ha : A ⊆ B) :
    IsolatedBy G P A I := by
  refine ⟨hi.1.mono_right hp, ?_⟩
  intro a h b hb
  exact hi.2 _ (Finset.inter_subset_inter ha (Finset.Subset.refl _) h) _
    (Finset.union_subset_union hp (Finset.sdiff_subset_sdiff ha (Finset.Subset.refl _)) hb)

theorem partial_rows (X Y : SiteRows G D 1) (B : Finset V) (h : ∀ v ∈ B, X v = Y v) :
    partialContraction X B = partialContraction Y B := by
  have he : activityOperators X B = activityOperators Y B := by
    funext v
    by_cases hv : v ∈ B
    · simp [activityOperators, hv, activeGram, h v hv]
    · simp [activityOperators, hv]
  rw [partialContraction, partialContraction, he]

theorem IsolatedBy.factor [NeZero D] (hi : IsolatedBy G O B I) (X : SiteRows G D 1)
    (x : gaussianGraphSamples G D 1) :
    filled X O B x = partition (B ∩ I) x * filled X O (B \ I) x := by
  have hd : Disjoint (B ∩ I) (O ∪ (B \ I)) := by
    refine Finset.disjoint_left.mpr fun a ha hb ↦ ?_
    have hx := (Finset.mem_inter.mp ha).2
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.disjoint_left.mp hi.1 hx h
    · exact (Finset.mem_sdiff.mp h).2 hx
  have he : O ∪ B = (B ∩ I) ∪ (O ∪ (B \ I)) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  unfold filled partition
  rw [he, bornPartialContraction_union_separated _ (NeZero.ne D) _ _ hd hi.2]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply partial_rows
    intro a ha
    simp [sampleRows, (Finset.mem_inter.mp ha).1]
  apply partial_rows
  intro a ha
  have hn : a ∉ I := by
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.disjoint_right.mp hi.1 h
    · exact (Finset.mem_sdiff.mp h).2
  simp [sampleRows, hn]

def localDet (X Y : SiteRows G D 1) (O P S : Finset V) (v : V) (x : gaussianGraphSamples G D 1) :=
  response (fun B ↦ filled X O B x) (fun B ↦ filled Y P B x) v S

theorem IsolatedBy.cancel [NeZero D] (hi : IsolatedBy G O B I) (hv : v ∈ I) (hp : P ⊆ O)
    (X Y : SiteRows G D 1) (x : gaussianGraphSamples G D 1) :
    localDet X Y O P B v x = 0 := by
  have hj := hi.mono hp (Finset.Subset.refl B)
  have hs : B.erase v \ I = B \ I := by
    ext a
    by_cases h : a = v
    · simp [h, hv]
    · simp [h]
  simp only [localDet, response]
  rw [hi.factor, hj.factor, (hi.mono (Finset.Subset.refl _) (Finset.erase_subset v B)).factor,
    (hj.mono (Finset.Subset.refl _) (Finset.erase_subset v B)).factor, hs]
  ring

theorem measurable_filled (X : SiteRows G D 1) (O B : Finset V) : Measurable (filled X O B) := by
  have hm (v : V) (i j : SiteIndex G D v) :
      Measurable (fun x : gaussianGraphSamples G D 1 ↦
        activityOperators (sampleRows X B x) (O ∪ B) v i j) := by
    by_cases hv : v ∈ B
    · simp only [activity_filled, hv, ite_true, rowMatrix, Matrix.submatrix_apply, row_gram,
        QICLean.ComplexGaussian.coordinate_apply]
      fun_prop
    · simp only [activity_filled, hv, ite_false]
      exact measurable_const
  unfold filled
  simp only [partialContraction, doubleContraction, Complex.re_sum]
  exact (Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_prod _ fun v _ ↦
      hm v (atSite v a) (atSite v b))).div_const _

def costlyPairs (G : SimpleGraph V) [DecidableRel G.Adj] (O S : Finset V) (k : ℕ) :=
  (pairTerms S).filter fun p ↦ k ≤ (freeCut G O (p.1 ∪ p.2)).card

theorem LocalBarrier.det_bound [NeZero D] (h : LocalBarrier G O S v k) (hp : P ⊆ O)
    (X Y : SiteRows G D 1) (x : gaussianGraphSamples G D 1) :
    |localDet X Y O P S v x| ≤
      ∑ p ∈ costlyPairs G O S k, |fixedCoeff X O p.1 x * fixedCoeff Y P p.2 x| := by
  let z := fun B ↦ filled X O B x
  let w := fun B ↦ filled Y P B x
  have hu (B) (hb : B ⊆ S) (hc : (freeCut G O B).card < k) (C) (ht : C ⊆ B) :
      response z w v C = 0 := by
    obtain ⟨I, hv, hi⟩ := h B hb hc
    exact (hi.mono (Finset.Subset.refl _) ht).cancel hv hp X Y x
  unfold localDet
  rw [response_restrict z w v S (fun B ↦ (freeCut G O B).card) k hu]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ oriented_abs z w v p)

/-- Exterior comparison on a finite box. No independence is imposed between
the two contractions, which use the very same fresh Gaussian samples. -/
theorem LocalBarrier.det_mean [NeZero D] (h : LocalBarrier G O S v (2 * k)) (hp : P ⊆ O)
    (hd : Disjoint O S) (X Y : SiteRows G D 1) :
    let μ := gaussianGraphLaw G D 1
    Integrable (localDet X Y O P S v) μ ∧
      (∫ x, |localDet X Y O P S v x| ∂μ) ≤
        4 ^ S.card * ((D : ℝ)⁻¹ ^ k * (partialContraction X O * partialContraction Y P)) := by
  intro μ
  let T := costlyPairs G O S (2 * k)
  let f := fun (p : Finset V × Finset V) x ↦ |fixedCoeff X O p.1 x * fixedCoeff Y P p.2 x|
  let c := (D : ℝ)⁻¹ ^ k * (partialContraction X O * partialContraction Y P)
  have ht (p) (ha : p ∈ T) : Integrable (f p) μ ∧ (∫ x, f p x ∂μ) ≤ c := by
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
    exact patch_pair X Y hp (hd.mono_right (Finset.mem_powerset.mp h₁))
      (hd.mono hp (Finset.mem_powerset.mp h₂)) hc
  have hi := integrable_finsetSum T fun p ha ↦ (ht p ha).1
  have hm : Measurable (localDet X Y O P S v) := by
    exact ((measurable_filled X O S).mul (measurable_filled Y P _)).sub
      ((measurable_filled X O _).mul (measurable_filled Y P S))
  have hu : Integrable (localDet X Y O P S v) μ := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact h.det_bound hp X Y x
  refine ⟨hu, (integral_mono hu.abs hi (h.det_bound hp X Y)).trans ?_⟩
  rw [integral_finsetSum T fun p ha ↦ (ht p ha).1]
  refine (Finset.sum_le_card_nsmul T _ c (fun p ha ↦ (ht p ha).2)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
    (mul_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _)))
  have hh : T.card ≤ 4 ^ S.card := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [pairTerms, Finset.card_product, Finset.card_powerset, ← mul_pow, show 2 * 2 = (4 : ℕ) by rfl]
  exact_mod_cast hh

end PEPSProofs.AmplitudeFinitePowers
