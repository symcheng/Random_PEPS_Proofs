import PEPSProofs.AmplitudeFinitePowersPinState
import PEPSProofs.AmplitudeFinitePowersRawEnergy
import PEPSProofs.AmplitudeFinitePowersAngular

/-! Centered coefficients on a fresh patch, keeping the exterior rows fixed. -/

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

open QICLean.ComplexGaussian

def sampleRows (X : SiteRows G D 1) (B : Finset V) (x : gaussianGraphSamples G D 1) :
    SiteRows G D 1 := fun v ↦ if v ∈ B then gaussianGraphRows x v else X v

def filled (X : SiteRows G D 1) (O B : Finset V) (x : gaussianGraphSamples G D 1) :=
  partialContraction (sampleRows X B x) (O ∪ B)

def fixedCoeff (X : SiteRows G D 1) (O A : Finset V) (x : gaussianGraphSamples G D 1) :=
  patchCoeff (fun B ↦ filled X O B x) A

def rowMatrix (v : V) (a : gaussianGraphSiteSample G D 1 v) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  let e := Fintype.equivFin (SiteIndex G D v)
  (gaussianProbeMatrix a).submatrix e e

def centeredSlot (X : SiteRows G D 1) (O A : Finset V) (v : V)
    (a : gaussianGraphSiteSample G D 1 v) :=
  let M := activityOperators X O v
  if v ∈ A then rowMatrix v a - M else M

theorem activity_filled (X : SiteRows G D 1) (O B : Finset V) (x : gaussianGraphSamples G D 1)
    (v : V) : activityOperators (sampleRows X B x) (O ∪ B) v =
      if v ∈ B then rowMatrix v (x v) else activityOperators X O v := by
  by_cases hv : v ∈ B
  · rw [ite_eq_left hv, activityOperators, ite_eq_left (Finset.mem_union_right _ hv)]
    rw [show activeGram (sampleRows X B x) v = activeGram (gaussianGraphRows x) v by
      simp [activeGram, sampleRows, hv]]
    exact gram_numbering x v
  · simp [activityOperators, activeGram, sampleRows, hv]

omit [DecidableRel G.Adj] in
theorem background_product (f g : V → ℂ) (S : Finset V) :
    (∏ v, if v ∈ S then f v else g v) =
      ∑ A ∈ S.powerset, ∏ v, if v ∈ A then f v - g v else g v := by
  rw [prod_selection]
  have h : (∏ v ∈ S, f v) = ∏ v ∈ S, ((f v - g v) + g v) := by simp
  rw [h, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  have hs := Finset.mem_powerset.mp ha
  have hd : Disjoint (S \ A) Sᶜ := Finset.disjoint_left.mpr fun v hv hn ↦
    (Finset.mem_compl.mp hn) (Finset.mem_sdiff.mp hv).1
  have he : S \ A ∪ Sᶜ = Aᶜ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    by_cases h' : v ∈ S
    · simp [h']
    · simp [h', mt (@hs v) h']
  rw [prod_selection, mul_assoc, ← Finset.prod_union hd, he]

theorem fixedCoeff_eq (X : SiteRows G D 1) (O A : Finset V) (x : gaussianGraphSamples G D 1) :
    (fixedCoeff X O A x : ℂ) = doubleContraction (fun v ↦ centeredSlot X O A v (x v)) /
      (D : ℂ) ^ Fintype.card (Edge G) := by
  refine complex_coefficient (fun B ↦ filled X O B x) (fun B ↦
    doubleContraction (fun v ↦ centeredSlot X O B v (x v)) /
      (D : ℂ) ^ Fintype.card (Edge G)) ?_ A
  intro S
  rw [filled, partial_complex, ← Finset.sum_div]
  congr 1
  unfold doubleContraction
  rw [Finset.sum_comm (s := S.powerset)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm (s := S.powerset)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let f (v : V) := rowMatrix v (x v) (atSite v a) (atSite v b)
  let g (v : V) := activityOperators X O v (atSite v a) (atSite v b)
  refine Eq.trans ?_ ((background_product f g S).trans ?_)
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [activity_filled]
    by_cases hv : v ∈ S <;> simp [hv, f, g]
  · refine Finset.sum_congr rfl fun B _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ B <;> simp [centeredSlot, f, g, hv]

theorem centered_row_pair {I : Type*} [Fintype I] [DecidableEq I] (i j k l : I) :
    let e := (1 : Matrix I I ℂ)
    let f := fun x : Row I ↦ (gaussianProbeMatrix x i j - e i j) *
      (gaussianProbeMatrix x k l - e k l)
    Integrable f (law (Fin 1 × I)) ∧ (∫ x, f x ∂law (Fin 1 × I)) = e i l * e k j := by
  intro e f
  have hm (a b : I) : (∫ x : Row I, gaussianProbeMatrix x a b ∂law (Fin 1 × I)) = e a b := by
    simp [row_gram, integral_coordinate_mul_conj, delta, e, Matrix.one_apply]
  obtain ⟨hp, hv⟩ := raw_pair i j k l
  have hi := (row_integrable i j).mul_const (e k l)
  have hj := (row_integrable k l).const_mul (e i j)
  have he (x : Row I) : f x = gaussianProbeMatrix x i j * gaussianProbeMatrix x k l -
      gaussianProbeMatrix x i j * e k l - e i j * gaussianProbeMatrix x k l + e i j * e k l := by
    unfold f
    ring
  rw [funext he]
  refine ⟨((hp.sub hi).sub hj).add (integrable_const _), ?_⟩
  rw [integral_add _ (integrable_const _), integral_sub _ hj,
    integral_sub hp hi, hv, integral_mul_const, integral_const_mul, hm, hm, integral_const,
    probReal_univ, one_smul]
  · unfold e
    ring
  · exact hp.sub hi
  · exact (hp.sub hi).sub hj

def slotPair (X : SiteRows G D 1) (O A : Finset V) (v : V)
    (i j : ReplicaIndex G D v) (a : gaussianGraphSiteSample G D 1 v) :=
  replicaTensor (centeredSlot X O A v a) (centeredSlot X O A v a) i j

theorem slot_pair (X : SiteRows G D 1) (hd : Disjoint O A) (v : V) (i j : ReplicaIndex G D v) :
    let μ := gaussianGraphSiteLaw G D 1 v
    Integrable (slotPair X O A v i j) μ ∧
      (∫ a, slotPair X O A v i j a ∂μ) = fixedField X O A v i j := by
  intro μ
  unfold slotPair
  by_cases ha : v ∈ A
  · have ho := Finset.disjoint_right.mp hd ha
    let e := Fintype.equivFin (SiteIndex G D v)
    have h := centered_row_pair (e i.1) (e j.1) (e i.2) (e j.2)
    have hs : (1 : Matrix (ReplicaIndex G D v) _ ℂ) i j.swap =
        (1 : Matrix (SiteIndex G D v) _ ℂ) i.1 j.2 *
          (1 : Matrix (SiteIndex G D v) _ ℂ) i.2 j.1 := by
      rw [← replicaTensor_one]
      rfl
    simp only [centeredSlot, fixedField, activityOperators, swapProfile, ha, ho, ite_true,
      ite_false, rowMatrix, replicaTensor, Matrix.of_apply, Matrix.sub_apply,
      Matrix.submatrix_apply, hs]
    simpa only [Matrix.one_apply, μ, gaussianGraphSiteLaw, e, Equiv.apply_eq_iff_eq] using h
  by_cases ho : v ∈ O
  · simp [centeredSlot, activityOperators, fixedField, ha, ho]
  · simp [centeredSlot, activityOperators, fixedField, ha, ho, replicaTensor_one,
      swapProfile]

theorem fixedCoeff_pair (X : SiteRows G D 1) (hd : Disjoint O A) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x ↦ ((fixedCoeff X O A x ^ 2 : ℝ) : ℂ)
    Integrable f μ ∧ (∫ x, f x ∂μ) = normalizedReplicaContraction (fixedField X O A) := by
  intro μ f
  have hf (x : gaussianGraphSamples G D 1) :
      f x = normalizedReplicaContraction (G := G) (fun v ↦
        replicaTensor (centeredSlot X O A v (x v)) (centeredSlot X O A v (x v))) := by
    dsimp only [f]
    rw [Complex.ofReal_pow, fixedCoeff_eq, sq, normalizedReplicaContraction_tensor]
  let K (a b : ReplicaLabels G D) (v : V) :=
    slotPair X O A v (replicaAtSite v a) (replicaAtSite v b)
  let F (a b : ReplicaLabels G D) (x : gaussianGraphSamples G D 1) : ℂ :=
    ∏ v, K a b v (x v)
  have hi (a b : ReplicaLabels G D) : Integrable (F a b) μ := by
    unfold F μ gaussianGraphLaw
    apply Integrable.fintype_prod_dep (f := K a b)
    exact fun v ↦ (slot_pair X hd v _ _).1
  rw [funext hf]
  unfold normalizedReplicaContraction replicaContraction
  refine ⟨(integrable_finsetSum _ (fun a _ ↦
    integrable_finsetSum _ (fun b _ ↦ hi a b))).div_const _, ?_⟩
  unfold F K slotPair at hi
  rw [integral_div, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  simp_rw [integral_finsetSum _ fun b _ ↦ hi _ b]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  refine (integral_fintype_prod_eq_prod (μ := gaussianGraphSiteLaw G D 1) (K a b)).trans ?_
  exact Finset.prod_congr rfl fun v _ ↦ (slot_pair X hd v _ _).2

/-- This second moment bound is uniform in all of the exterior rows, even if the
exterior contraction vanishes. Only edges with both ends outside O count. -/
theorem fixedCoeff_second [NeZero D] (X : SiteRows G D 1) (hd : Disjoint O A) :
    let μ := gaussianGraphLaw G D 1
    Integrable (fun x ↦ fixedCoeff X O A x ^ 2) μ ∧
      (∫ x, fixedCoeff X O A x ^ 2 ∂μ) ≤
        (D : ℝ)⁻¹ ^ (pinCut G O A).card * partialContraction X O ^ 2 := by
  intro μ
  obtain ⟨hi, he⟩ := fixedCoeff_pair X hd
  rw [integral_complex_ofReal] at he
  refine ⟨hi.re, ?_⟩
  have h := field_bound X O A
  rw [← he, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  exact h

end PEPSProofs.AmplitudeFinitePowers
