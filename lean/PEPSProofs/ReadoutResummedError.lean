import PEPSProofs.ReadoutExteriorResummation
import PEPSProofs.ReadoutReduction
import PEPSProofs.ReadoutExterior

/-! The original Gaussian readout error with the paper's resummed exterior
factors, with fixed history and root throughout the identity. -/

open ManyBody (Edge)
open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The scalar activity of a single marked root component. -/
def rootActivity (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) : ℝ :=
  let M := weightedOperators A (effectWeight q h) Finset.univ
  let K := weightedGram A (fun _ ↦ flipWeight q a) v
  (normalizedReplicaContraction (replicaActivity M B (S.erase v) v K)).re

/-- The marked activity uses exactly the tensors on its own support. -/
theorem rootActivity_congr (A A' : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) (hv : v ∈ S) (heq : ∀ w ∈ S, A w = A' w) :
    rootActivity A q h B S v a = rootActivity A' q h B S v a := by
  have h_op (w : V) (hw : w ∈ S) :
      weightedOperators A (effectWeight q h) Finset.univ w =
        weightedOperators A' (effectWeight q h) Finset.univ w := by
    simp [weightedOperators, weightedGram, heq w hw]
  have h_root : weightedGram A (fun _ ↦ flipWeight q a) v =
      weightedGram A' (fun _ ↦ flipWeight q a) v := by simp [weightedGram, heq v hv]
  unfold rootActivity
  rw [h_root]
  refine congrArg (fun Y ↦ (normalizedReplicaContraction Y).re) ?_
  funext w
  by_cases hwv : w = v
  · subst w
    simp [replicaActivity, h_op v hv]
  · by_cases hwS : w ∈ S.erase v
    · simp only [replicaActivity, Function.update_of_ne hwv, hwS, ite_true, h_op w (Finset.mem_of_mem_erase hwS)]
    · simp only [replicaActivity, Function.update_of_ne hwv, hwS, ite_false]

/-- The product (T_S F_h(V\setminus N[S]) F_h(B\setminus N[S])) summed
over the root components reaching past `B`. -/
def resummedActivity (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B : Finset V) (v : V) (a : Fin 2) : ℝ :=
  ∑ S ∈ exteriorRootComponents G B v, rootActivity A q h B S v a *
    (contraction A q h (componentExterior G S) * contraction A q h (B ∩ componentExterior G S))

private theorem normalized_truncate_weightedOperators (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (h : V → Option (Fin 2)) (U : Finset V) :
    doubleContraction (truncateOperators (weightedOperators A (effectWeight q h) Finset.univ) U) /
      (D : ℂ) ^ Fintype.card (Edge G) = (contraction A q h U : ℂ) := by
  let w := effectWeight q h
  have h_trunc : truncateOperators (weightedOperators A w Finset.univ) U = weightedOperators A w U := by
    funext v
    simp [truncateOperators, weightedOperators]
  change doubleContraction (truncateOperators (weightedOperators A w Finset.univ) U) /
    (D : ℂ) ^ Fintype.card (Edge G) = _
  rw [h_trunc]
  have h_im := doubleContraction_weightedOperators_im A w (effectWeight_nonneg hq hq₁ h) U
  have h_real : doubleContraction (weightedOperators A w U) =
      ((doubleContraction (weightedOperators A w U)).re : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simpa only [Complex.ofReal_im] using h_im
  rw [h_real, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  rfl

/-- The original surviving support sum reduces to the paper's resummed
root and exterior terms. -/
theorem exteriorActivity_eq_resummedActivity (A : SiteRows G D 2) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (hD : D ≠ 0) (h : V → Option (Fin 2)) (B : Finset V) (v : V) (a : Fin 2) :
    (exteriorActivity A q h B v a).re / ((D : ℝ) ^ Fintype.card (Edge G)) ^ 2 =
      resummedActivity A q h B v a := by
  let M := weightedOperators A (effectWeight q h) Finset.univ
  let K := weightedGram A (fun _ ↦ flipWeight q a) v
  have h_re (z : ℂ) (x : ℝ) : (z / (x : ℂ)).re = z.re / x := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm z, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
  have h_normal : (exteriorActivity A q h B v a).re / ((D : ℝ) ^ Fintype.card (Edge G)) ^ 2 =
      (normalizedReplicaContraction (replicaFull M B v K)).re := by
    unfold exteriorActivity
    change (∑ T ∈ ((Finset.univ.erase v).powerset.filter (fun T ↦ ¬replicaRootComponent G T v ⊆ B)),
      replicaContraction (replicaActivity M B T v K)).re / _ = _
    rw [← replicaFull_sum_exterior_activity]
    unfold normalizedReplicaContraction
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow, h_re]
  rw [h_normal, normalizedReplicaFull_resum M B v K hD, Complex.re_sum]
  unfold resummedActivity
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h_trunc (U : Finset V) : doubleContraction (truncateOperators M U) / (D : ℂ) ^ Fintype.card (Edge G) =
      (contraction A q h U : ℂ) := normalized_truncate_weightedOperators A hq hq₁ h U
  rw [h_trunc, h_trunc, ← Complex.ofReal_mul, mul_comm, Complex.re_ofReal_mul]
  change _ * rootActivity A q h B S v a = _
  rw [mul_comm]

/-- The same weighted conditional error with the exterior factors exposed. -/
def stepErrorFromResummation (A : SiteRows G D 2) (q : ℝ) (H : Finset V) (B : Finset V) (v : V) : ℝ :=
  ∑ h : H → Fin 2, (∑ a : Fin 2, |resummedActivity A q (history H h) B v a| /
    ((2 : ℝ) ^ (H.card + 1) * contraction A q (fun _ ↦ none) Finset.univ *
      contraction A q (history H h) B)) / 2

theorem stepErrorFromActivities_eq_stepErrorFromResummation (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (H : Finset V) (B : Finset V) (v : V) :
    stepErrorFromActivities A q H B v = stepErrorFromResummation A q H B v := by
  unfold stepErrorFromActivities stepErrorFromResummation
  refine Finset.sum_congr rfl fun h _ ↦ congrArg (· / 2) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← exteriorActivity_eq_resummedActivity A hq hq₁ hD, abs_div,
    abs_of_nonneg (sq_nonneg ((D : ℝ) ^ Fintype.card (Edge G)))]

/-- Resummation for the noisy binary conditional error on the original
Gaussian PEPS torus. The histories are still drawn according to their
actual noisy Born probabilities. -/
theorem torusStepError_eq_integral_stepErrorFromResummation {L : ℕ} [NeZero L] [Fact (1 < L)]
    (D : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ) :
    torusStepError D q H v R = ∫ z, stepErrorFromResummation (gaussianGraphRows z) q H (torusPrefixBall v R) v ∂
      gaussianGraphLaw (torusGraph L L) D 2 := by
  rw [torusStepError_eq_integral_stepErrorFromActivities D hq hq₁ hD]
  simp only [stepErrorFromActivities_eq_stepErrorFromResummation _ hq.le hq₁.le hD]

end PEPSProofs.ReadoutBorn
