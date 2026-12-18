import PEPSProofs.CheckerboardSevenBondSites
import PEPSProofs.ReadoutWickNetwork

/-! One centered or inactive replica slot, with its incident bond labels fixed. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (IncidentEdge)
open MeasureTheory
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {J : Type*} [Fintype J] [DecidableEq J]

variable {v : V}

abbrev leftIndex (q : LocalPair G D v) : SiteIndex G D v := fun e ↦ (q e).1
abbrev rightIndex (q : LocalPair G D v) : SiteIndex G D v := fun e ↦ (q e).2

def singleEntry (w : Fin 2 → ℝ) (b : Prop) [Decidable b] (v : V)
    (q : LocalPair G D v) (x : gaussianGraphSiteSample G D 2 v) :=
  if b then wickWeightedSitePair w (Fintype.equivFin _ (leftIndex q))
    (Fintype.equivFin _ (rightIndex q)) x
  else wickDelta (leftIndex q) (rightIndex q)

def slot (w : Fin 2 → ℝ) (b : Prop) [Decidable b] (v : V)
    (i : SiteIndex G (D ^ 2) v) (x : gaussianGraphSiteSample G D 2 v) : ℂ :=
  ∑ q, localChange v i q * singleEntry w b v q x

theorem slot_inactive (w : Fin 2 → ℝ) {b : Prop} [Decidable b] (hb : ¬b) (v : V)
    (i : SiteIndex G (D ^ 2) v) (x : gaussianGraphSiteSample G D 2 v) :
    slot w b v i x = unitCoeff v i := by
  rw [← coefficients_one (G := G) (D := D) (fun _ ↦ 1) v rfl]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg (_ * ·) ?_
  simp only [singleEntry, hb, ite_false, siteEntry, wickDelta, Matrix.one_apply, eq_comm]

theorem slot_active (w : V → Fin 2 → ℝ) {b : Prop} [Decidable b] (hb : b) (v : V)
    (hw : ∑ s, w v s = 1) (i : SiteIndex G (D ^ 2) v) (z : gaussianGraphSamples G D 2) :
    slot (w v) b v i (z v) =
      coefficients (weightedGram (gaussianGraphRows z) w) v i - unitCoeff v i := by
  rw [← coefficients_one (G := G) (D := D) (fun _ ↦ 1) v rfl]
  unfold coefficients slot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← mul_sub, singleEntry, ite_eq_left hb, wickWeightedSitePair_eq_centeredGram z w v hw]
  rfl

omit [NeZero D] in
theorem entries_product (w : J → Fin 2 → ℝ) (T : Finset J) (v : V) (q : J → LocalPair G D v)
    (x : gaussianGraphSiteSample G D 2 v) :
    ∏ j, singleEntry (w j) (j ∈ T) v (q j) x =
      wickReplicaSite w T v (fun j ↦ leftIndex (q j)) (fun j ↦ rightIndex (q j)) x := by
  rw [← Finset.prod_mul_prod_compl T, mul_comm, ← Finset.prod_coe_sort T, wickReplicaSite]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_compl.mp hj)
  exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left j.property

def slotProduct (w : J → Fin 2 → ℝ) (T : Finset J) (v : V)
    (i : J → SiteIndex G (D ^ 2) v) (x : gaussianGraphSiteSample G D 2 v) :=
  ∏ j, slot (w j) (j ∈ T) v (i j) x

theorem slotProduct_expand (w : J → Fin 2 → ℝ) (T : Finset J) (v : V)
    (i : J → SiteIndex G (D ^ 2) v) (x : gaussianGraphSiteSample G D 2 v) :
    slotProduct w T v i x =
      ∑ q : J → LocalPair G D v, (∏ j, localChange v (i j) (q j)) *
        wickReplicaSite w T v (fun j ↦ leftIndex (q j)) (fun j ↦ rightIndex (q j)) x := by
  unfold slotProduct slot
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.prod_mul_distrib, entries_product]

omit [NeZero D] in
theorem entries_integrable (w : J → Fin 2 → ℝ) (T : Finset J) (v : V)
    (q : J → LocalPair G D v) :
    Integrable (wickReplicaSite w T v (fun j ↦ leftIndex (q j)) (fun j ↦ rightIndex (q j)))
      (gaussianGraphSiteLaw G D 2 v) := by
  unfold wickReplicaSite gaussianGraphSiteLaw
  exact (wickWeightedProduct_integrable _ _ _).const_mul _

theorem slotProduct_integrable (w : J → Fin 2 → ℝ) (T : Finset J) (v : V)
    (i : J → SiteIndex G (D ^ 2) v) :
    Integrable (slotProduct w T v i) (gaussianGraphSiteLaw G D 2 v) := by
  rw [show slotProduct w T v i = _ from funext (slotProduct_expand w T v i)]
  exact integrable_finsetSum _ fun q _ ↦ (entries_integrable w T v q).const_mul _

def siteSpin (v : V) (i : J → SiteIndex G (D ^ 2) v) (π : Equiv.Perm J) : ℂ :=
  ∑ q : J → LocalPair G D v, (∏ j, localChange v (i j) (q j)) *
    wickMatchingWeight (fun j ↦ leftIndex (q j)) (fun j ↦ rightIndex (q j)) π

/-- Evaluate all replicas of a site before summing any of its bond labels. -/
theorem slotProduct_integral (w : J → Fin 2 → ℝ) (T : Finset J) (v : V)
    (i : J → SiteIndex G (D ^ 2) v) :
    (∫ x, slotProduct w T v i x ∂gaussianGraphSiteLaw G D 2 v) =
      ∑ π : Equiv.Perm T, wickReplicaCoefficient w T π * siteSpin v i (Equiv.Perm.ofSubtype π) := by
  simp_rw [slotProduct_expand]
  rw [integral_finsetSum _ (fun q _ ↦ (entries_integrable w T v q).const_mul _)]
  simp_rw [integral_const_mul, wickReplicaSite_integral, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [siteSpin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ mul_left_comm _ _ _

end PEPSProofs.ReadoutBorn.CheckerboardSeven
