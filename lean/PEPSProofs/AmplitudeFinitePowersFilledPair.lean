import PEPSProofs.AmplitudeFinitePowersPowerLimit

/-! The second moment on a resampled patch with an arbitrary fixed exterior. -/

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

def freshSlot (X : SiteRows G D 1) (O I : Finset V) (v : V)
    (a : gaussianGraphSiteSample G D 1 v) :=
  if v ∈ I then rowMatrix v a else activityOperators X O v

theorem fresh_pair (X : SiteRows G D 1) (hd : Disjoint O I) (v : V) (i j : ReplicaIndex G D v) :
    let μ := gaussianGraphSiteLaw G D 1 v
    let f := fun a ↦ replicaTensor (freshSlot X O I v a) (freshSlot X O I v a) i j
    let g := fixedField X O ∅ v i j
    Integrable f μ ∧ (∫ a, f a ∂μ) = if v ∈ I then g + fixedField X O I v i j else g := by
  intro μ f g
  by_cases hv : v ∈ I
  · have ho := Finset.disjoint_right.mp hd hv
    let e := Fintype.equivFin (SiteIndex G D v)
    have h := raw_pair (e i.1) (e j.1) (e i.2) (e j.2)
    have hs (k : ReplicaIndex G D v) : (1 : Matrix (ReplicaIndex G D v) _ ℂ) i k =
        (1 : Matrix (SiteIndex G D v) _ ℂ) i.1 k.1 * (1 : Matrix (SiteIndex G D v) _ ℂ) i.2 k.2 := by
      rw [← replicaTensor_one]
      rfl
    have hs' : (1 : Matrix (ReplicaIndex G D v) _ ℂ) i j.swap =
        (1 : Matrix (SiteIndex G D v) _ ℂ) i.1 j.2 * (1 : Matrix (SiteIndex G D v) _ ℂ) i.2 j.1 :=
      hs j.swap
    simp only [f, g, freshSlot, fixedField, swapProfile, hv, ho, Finset.notMem_empty,
      ite_true, ite_false, rowMatrix, replicaTensor, Matrix.of_apply, Matrix.submatrix_apply, hs j, hs']
    simpa only [Matrix.one_apply, μ, gaussianGraphSiteLaw, e, Equiv.apply_eq_iff_eq] using h
  by_cases ho : v ∈ O
  · simp [f, g, freshSlot, activityOperators, fixedField, hv, ho]
  · simp [f, g, freshSlot, activityOperators, fixedField, hv, ho, replicaTensor_one, swapProfile]

theorem filled_pair (X : SiteRows G D 1) (hd : Disjoint O I) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x ↦ ((filled X O I x ^ 2 : ℝ) : ℂ)
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      ∑ A ∈ I.powerset, normalizedReplicaContraction (fixedField X O A) := by
  intro μ f
  have hf (x : gaussianGraphSamples G D 1) :
      f x = normalizedReplicaContraction (G := G) (fun v ↦
        replicaTensor (freshSlot X O I v (x v)) (freshSlot X O I v (x v))) := by
    have hs : activityOperators (sampleRows X I x) (O ∪ I) = fun v ↦ freshSlot X O I v (x v) :=
      funext (activity_filled X O I x)
    dsimp only [f, filled]
    rw [Complex.ofReal_pow, partial_complex, hs, sq, normalizedReplicaContraction_tensor]
  let K (a b : ReplicaLabels G D) (v : V) (x : gaussianGraphSiteSample G D 1 v) :=
    replicaTensor (freshSlot X O I v x) (freshSlot X O I v x) (replicaAtSite v a) (replicaAtSite v b)
  let F (a b : ReplicaLabels G D) (x : gaussianGraphSamples G D 1) : ℂ := ∏ v, K a b v (x v)
  have hi (a b : ReplicaLabels G D) : Integrable (F a b) μ := by
    unfold F μ gaussianGraphLaw
    apply Integrable.fintype_prod_dep (f := K a b)
    exact fun v ↦ (fresh_pair X hd v _ _).1
  rw [funext hf]
  unfold normalizedReplicaContraction replicaContraction
  refine ⟨(integrable_finsetSum _ (fun a _ ↦
    integrable_finsetSum _ (fun b _ ↦ hi a b))).div_const _, ?_⟩
  unfold F K at hi
  rw [integral_div, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  simp_rw [integral_finsetSum _ fun b _ ↦ hi _ b]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm (s := I.powerset)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm (s := I.powerset)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine (integral_fintype_prod_eq_prod (μ := gaussianGraphSiteLaw G D 1) (K a b)).trans ?_
  let w (A : Finset V) (v : V) := fixedField X O A v (replicaAtSite v a) (replicaAtSite v b)
  refine Eq.trans ?_ ((background_product (fun v ↦ w ∅ v + w I v) (w ∅) I).trans ?_)
  · exact Finset.prod_congr rfl fun v _ ↦ (fresh_pair X hd v _ _).2
  · refine Finset.sum_congr rfl fun A hA ↦ Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ A
    · rw [ite_eq_left hv, add_sub_cancel_left]
      have hi' := Finset.mem_powerset.mp hA hv
      simp [w, fixedField, swapProfile, hv, hi', Finset.disjoint_right.mp hd hi']
    · by_cases ho : v ∈ O <;> simp [w, fixedField, swapProfile, hv, ho]

def fieldWeight (X : SiteRows G D 1) (O A : Finset V) : ℝ :=
  (normalizedReplicaContraction (fixedField X O A)).re

theorem fieldWeight_nonneg (X : SiteRows G D 1) (hd : Disjoint O A) :
    0 ≤ fieldWeight X O A := by
  have he := (fixedCoeff_pair X hd).2
  rw [integral_complex_ofReal] at he
  rw [fieldWeight, ← he, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem filled_second (X : SiteRows G D 1) (hd : Disjoint O I) :
    (∫ x, filled X O I x ^ 2 ∂gaussianGraphLaw G D 1) =
      ∑ A ∈ I.powerset, fieldWeight X O A := by
  have he := (filled_pair X hd).2
  rw [integral_complex_ofReal] at he
  simpa only [Complex.ofReal_re, Complex.re_sum, fieldWeight] using congrArg Complex.re he

end PEPSProofs.AmplitudeFinitePowers
