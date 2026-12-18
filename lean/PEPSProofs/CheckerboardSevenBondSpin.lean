import PEPSProofs.CheckerboardSevenBondSlot

/-! Keep an independent trace at each end of a bond after the site Wick sum. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (IncidentEdge)
open MeasureTheory
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {J : Type*} [Fintype J] [DecidableEq J]

omit [NeZero D] [DecidableEq J] in
theorem matching_legs (v : V) (q : J → LocalPair G D v) (π : Equiv.Perm J) :
    wickMatchingWeight (fun j ↦ leftIndex (q j)) (fun j ↦ rightIndex (q j)) π =
      ∏ e : IncidentEdge G v, wickMatchingWeight (fun j ↦ (q j e).1) (fun j ↦ (q j e).2) π := by
  unfold wickMatchingWeight
  rw [Finset.prod_comm (s := (Finset.univ : Finset (IncidentEdge G v)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [wickDelta, leftIndex, rightIndex, Fintype.prod_ite_zero,
    Finset.prod_const_one, funext_iff]

def legTerm (v : V) (e : IncidentEdge G v) (i : J → Fin (D ^ 2)) (π : Equiv.Perm J)
    (q : J → Pair D) :=
  (∏ j, leg v e (i j) (q j)) * wickMatchingWeight (fun j ↦ (q j).1) (fun j ↦ (q j).2) π

def legSpin (v : V) (e : IncidentEdge G v) (i : J → Fin (D ^ 2)) (π : Equiv.Perm J) :=
  ∑ q, legTerm v e i π q

theorem siteSpin_product (v : V) (i : J → SiteIndex G (D ^ 2) v) (π : Equiv.Perm J) :
    siteSpin v i π =
      ∏ e : IncidentEdge G v, legSpin v e (fun j ↦ i j e) π := by
  unfold legSpin
  rw [Fintype.prod_sum, siteSpin]
  let E := Equiv.piComm (fun (_ : J) (_ : IncidentEdge G v) ↦ Pair D)
  refine Fintype.sum_equiv E _ _ fun q ↦ ?_
  simp only [legTerm, Finset.prod_mul_distrib, matching_legs, localChange]
  rw [Finset.prod_comm]
  rfl

open ManyBody (Edge)
open TNLean.PEPS (edgeLeftIncident edgeRightIncident prod_incident_eq_prod_edge)

def spinMatch (q : J → Pair D) (π : Equiv.Perm J) :=
  wickMatchingWeight (fun j ↦ (q j).1) (fun j ↦ (q j).2) π

def leftSpin (i : J → Fin (D ^ 2)) (π : Equiv.Perm J) :=
  ∑ q : J → Pair D, (∏ j, bondKernel (i j) (q j)) * spinMatch q π

def rightSpin (i : J → Fin (D ^ 2)) (π : Equiv.Perm J) :=
  ∑ q : J → Pair D, (∏ j, bondKernel (i j) (q j).swap) * spinMatch q π

def edgeSpin (i : J → Fin (D ^ 2)) (π σ : Equiv.Perm J) := leftSpin i π * rightSpin i σ

omit [Fintype V] [DecidableRel G.Adj] in
theorem legSpin_ends (e : Edge G) (i : J → Fin (D ^ 2)) (π σ : Equiv.Perm J) :
    legSpin e.val.1 (edgeLeftIncident e) i π * legSpin e.val.2 (edgeRightIncident e) i σ =
      edgeSpin i π σ := by
  simp only [legSpin, legTerm, leg, edgeLeftIncident, edgeRightIncident, ite_true,
    ne_of_lt e.2.1, ite_false]
  rfl

theorem spins_to_edges (i : Edge G → J → Fin (D ^ 2)) (π : V → Equiv.Perm J) :
    ∏ v, siteSpin v (fun j ↦ atSite v (fun e ↦ i e j)) (π v) =
      ∏ e : Edge G, edgeSpin (i e) (π e.val.1) (π e.val.2) := by
  simp_rw [siteSpin_product]
  refine (prod_incident_eq_prod_edge (G := G)
    (fun v e ↦ legSpin v e (i e.val) (π v))).trans ?_
  exact Finset.prod_congr rfl fun e _ ↦ legSpin_ends e _ _ _

def fixedNetwork (w : V → J → Fin 2 → ℝ) (T : V → Finset J)
    (i : Edge G → J → Fin (D ^ 2)) (z : gaussianGraphSamples G D 2) :=
  ∏ v, slotProduct (w v) (T v) v (fun j ↦ atSite v (fun e ↦ i e j)) (z v)

theorem fixedNetwork_integrable (w : V → J → Fin 2 → ℝ) (T : V → Finset J)
    (i : Edge G → J → Fin (D ^ 2)) :
    Integrable (fixedNetwork w T i) (gaussianGraphLaw G D 2) := by
  unfold fixedNetwork gaussianGraphLaw
  apply Integrable.fintype_prod_dep
  exact fun v ↦ slotProduct_integrable _ _ v _

def fixedSum (w : V → J → Fin 2 → ℝ) (T : V → Finset J)
    (i : Edge G → J → Fin (D ^ 2)) : ℂ :=
  ∑ π : (v : V) → Equiv.Perm (T v), (∏ v, wickReplicaCoefficient (w v) (T v) (π v)) *
    ∏ e : Edge G, edgeSpin (i e) (Equiv.Perm.ofSubtype (π e.val.1))
      (Equiv.Perm.ofSubtype (π e.val.2))

/-- Fixed labels, physical weights and masks on the original graph. -/
theorem fixedNetwork_integral (w : V → J → Fin 2 → ℝ) (T : V → Finset J)
    (i : Edge G → J → Fin (D ^ 2)) :
    (∫ z, fixedNetwork w T i z ∂gaussianGraphLaw G D 2) = fixedSum w T i := by
  unfold fixedNetwork gaussianGraphLaw fixedSum
  rw [integral_fintype_prod_eq_prod]
  simp_rw [slotProduct_integral, Fintype.prod_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ congrArg (_ * ·) ?_
  exact spins_to_edges i (fun v ↦ Equiv.Perm.ofSubtype (π v))

end PEPSProofs.ReadoutBorn.CheckerboardSeven
