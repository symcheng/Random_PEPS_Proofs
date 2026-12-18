import PEPSProofs.AmplitudeFinitePowersSingleton
import PEPSProofs.ReadoutSeparatedContraction

/-! Mixed moments of the actual centered patch coefficients as a two-replica network. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

/-- Only the two legs of the same normalized Gaussian row are correlated. -/
def localReplica (A B : Finset V) (v : V) (x : gaussianGraphSiteSample G D 1 v) :=
  replicaTensor (if v ∈ A then siteFluctuation v x else 1)
    (if v ∈ B then siteFluctuation v x else 1)

def meanReplica (A B : Finset V) : ReplicaOperators G D :=
  fun v ↦ Matrix.of fun i j ↦ ∫ x, localReplica A B v x i j ∂gaussianGraphSiteLaw G D 1 v

theorem local_integrable (A B : Finset V) (v : V) (i j : ReplicaIndex G D v) :
    Integrable (fun x ↦ localReplica A B v x i j) (gaussianGraphSiteLaw G D 1 v) := by
  let e := Fintype.equivFin (SiteIndex G D v)
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;>
    simp only [localReplica, replicaTensor, Matrix.of_apply, ha, hb, ite_true, ite_false]
  · exact (fluctuation_pair (e i.1) (e j.1) (e i.2) (e j.2)).1
  · exact (fluctuation_mean (e i.1) (e j.1)).1.mul_const _
  · exact (fluctuation_mean (e i.2) (e j.2)).1.const_mul _
  · exact integrable_const _

theorem meanReplica_unmatched {A B : Finset V} {v : V} (h : ¬ (v ∈ A ↔ v ∈ B)) :
    meanReplica (G := G) (D := D) A B v = 0 := by
  ext i j
  let e := Fintype.equivFin (SiteIndex G D v)
  by_cases ha : v ∈ A
  · have hb : v ∉ B := fun hb ↦ h (iff_of_true ha hb)
    simp only [meanReplica, Matrix.of_apply, localReplica, ha, hb, ite_true, ite_false,
      replicaTensor, Matrix.zero_apply, integral_mul_const]
    exact (congrArg (· * (1 : Matrix _ _ ℂ) i.2 j.2)
      (fluctuation_mean (e i.1) (e j.1)).2).trans (zero_mul _)
  · have hb : v ∈ B := by by_contra hn; exact h (iff_of_false ha hn)
    simp only [meanReplica, Matrix.of_apply, localReplica, ha, hb, ite_true, ite_false,
      replicaTensor, Matrix.zero_apply, integral_const_mul]
    exact (congrArg ((1 : Matrix _ _ ℂ) i.1 j.1 * ·)
      (fluctuation_mean (e i.2) (e j.2)).2).trans (mul_zero _)

theorem meanReplica_self (A : Finset V) (v : V) (i j : ReplicaIndex G D v) :
    let n : ℂ := Fintype.card (SiteIndex G D v)
    let e := (1 : Matrix (ReplicaIndex G D v) _ ℂ)
    meanReplica A A v i j = if v ∈ A then (n * e i j.swap - e i j) / (n + 1) else e i j := by
  let e := Fintype.equivFin (SiteIndex G D v)
  by_cases hv : v ∈ A
  · have h := (fluctuation_pair (e i.1) (e j.1) (e i.2) (e j.2)).2
    have hid (a b : SiteIndex G D v) : (1 : Matrix _ _ ℂ) (e a) (e b) = (1 : Matrix _ _ ℂ) a b := by
      simp [Matrix.one_apply]
    rw [meanReplica, Matrix.of_apply]
    simp only [localReplica, hv, ite_true, replicaTensor, siteFluctuation, Matrix.of_apply,
      Matrix.submatrix_apply]
    simp only [Fintype.card_fin, hid] at h
    rw [← replicaTensor_one]
    exact h
  · simp [meanReplica, localReplica, hv, replicaTensor_one]

theorem pair_integral (A B : Finset V) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (↑(randomCoeff A x * randomCoeff B x) : ℂ)
    Integrable f μ ∧ (∫ x, f x ∂μ) = normalizedReplicaContraction (meanReplica (G := G) (D := D) A B) := by
  intro μ f
  have hf (x : gaussianGraphSamples G D 1) :
      f x = normalizedReplicaContraction (G := G) (fun v ↦ localReplica A B v (x v)) := by
    dsimp only [f]
    rw [Complex.ofReal_mul, randomCoeff_eq, randomCoeff_eq, ← normalizedReplicaContraction_tensor]
    rfl
  let K (a b : ReplicaLabels G D) (v : V) (x : gaussianGraphSiteSample G D 1 v) :=
    localReplica A B v x (replicaAtSite v a) (replicaAtSite v b)
  let F (a b : ReplicaLabels G D) (x : gaussianGraphSamples G D 1) : ℂ :=
    ∏ v, localReplica A B v (x v) (replicaAtSite v a) (replicaAtSite v b)
  have hi (a b : ReplicaLabels G D) : Integrable (F a b) μ := by
    unfold F μ gaussianGraphLaw
    apply Integrable.fintype_prod_dep (f := K a b)
    exact fun v ↦ local_integrable A B v (replicaAtSite v a) (replicaAtSite v b)
  rw [funext hf]
  unfold normalizedReplicaContraction replicaContraction
  refine ⟨(integrable_finsetSum _ (fun a _ ↦
    integrable_finsetSum _ (fun b _ ↦ hi a b))).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  simp_rw [integral_finsetSum _ fun b _ ↦ hi _ b]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact integral_fintype_prod_eq_prod (μ := gaussianGraphSiteLaw G D 1) (K a b)

theorem randomCoeff_integrable_mul (A B : Finset V) :
    Integrable (fun x ↦ randomCoeff A x * randomCoeff B x) (gaussianGraphLaw G D 1) := by
  exact (pair_integral (G := G) (D := D) A B).1.re

theorem randomCoeff_orthogonal {A B : Finset V} (hne : A ≠ B) :
    (∫ x, randomCoeff A x * randomCoeff B x ∂gaussianGraphLaw G D 1) = 0 := by
  have hex : ∃ v, ¬ (v ∈ A ↔ v ∈ B) := by
    by_contra! h
    exact hne (Finset.ext h)
  obtain ⟨v, hv⟩ := hex
  have h := (pair_integral (G := G) (D := D) A B).2
  rw [integral_complex_ofReal, normalizedReplicaContraction, replicaContraction] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_zero, Finset.sum_eq_zero, zero_div]
  intro a _
  refine Finset.sum_eq_zero fun b _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) ?_
  rw [meanReplica_unmatched hv, Matrix.zero_apply]

theorem randomCoeff_second_replica (A : Finset V) :
    Complex.ofReal (∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw G D 1) =
      normalizedReplicaContraction (meanReplica (G := G) (D := D) A A) := by
  simpa only [sq, integral_complex_ofReal] using (pair_integral (G := G) (D := D) A A).2

end PEPSProofs.AmplitudeFinitePowers
