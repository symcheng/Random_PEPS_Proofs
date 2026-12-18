import PEPSProofs.CheckerboardSevenBondSites

/-! Identify the coefficient network with the normalized double contraction.
TNLean regroups the incident legs and removes the identity on each bond.
Its endpoint pair is ordered head then tail. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (graphBondNetwork graphInsertedBondNetwork graphInsertedBondNetwork_one
  graphSiteBondEndpointEquiv prod_incident_eq_prod_edge edgeLeftIncident edgeRightIncident)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

abbrev LocalInputs (G : SimpleGraph V) (D : ℕ) := (v : V) → LocalPair G D v

def asTensor (M : SiteOperators G D) (v : V) (q : LocalPair G D v) (_ : Unit) : ℂ :=
  siteEntry M v q

omit [NeZero D] in
theorem pair_network (M : SiteOperators G D) :
    graphBondNetwork (asTensor M) (fun _ ↦ ()) = doubleContraction M := by
  let e := Equiv.arrowProdEquivProdArrow (Edge G) (fun _ ↦ Fin D) (fun _ ↦ Fin D)
  rw [doubleContraction, ← Fintype.sum_prod_type', graphBondNetwork, ← e.symm.sum_comp]
  rfl

def bondDelta (e : Edge G) (q : LocalInputs G D) : ℂ :=
  (1 : Matrix (Pair D) (Pair D) ℂ) (q e.val.2 (edgeRightIncident e)) (q e.val.1 (edgeLeftIncident e))

omit [NeZero D] in
theorem delta_network (M : SiteOperators G D) :
    ∑ q : LocalInputs G D, (∏ e, bondDelta e q) * ∏ v, siteEntry M v (q v) =
      doubleContraction M := by
  rw [← pair_network, ← graphInsertedBondNetwork_one, graphInsertedBondNetwork]
  let e := graphSiteBondEndpointEquiv (Γ := G) (X := Pair D)
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine congrArg (· * ∏ v, siteEntry M v (e.symm q v)) (Finset.prod_congr rfl fun a _ ↦ ?_)
  unfold bondDelta e
  rw [TNLean.PEPS.graphSiteBondEndpointEquiv_symm_head, TNLean.PEPS.graphSiteBondEndpointEquiv_symm_tail]

def bondChange (q : LocalInputs G D) (e : Edge G) (j : Fin (D ^ 2)) : ℂ :=
  leg e.val.1 (edgeLeftIncident e) j (q e.val.1 (edgeLeftIncident e)) *
    leg e.val.2 (edgeRightIncident e) j (q e.val.2 (edgeRightIncident e))

theorem group_legs (q : LocalInputs G D) (a : Edge G → Fin (D ^ 2)) :
    ∏ v, localChange v (atSite v a) (q v) = ∏ e, bondChange q e (a e) := by
  exact prod_incident_eq_prod_edge (G := G) (fun v e ↦ leg v e (a e.val) (q v e))

theorem sum_legs (q : LocalInputs G D) :
    ∑ a : Edge G → Fin (D ^ 2), ∏ v, localChange v (atSite v a) (q v) =
      ((D : ℂ) ^ Fintype.card (Edge G))⁻¹ * ∏ e, bondDelta e q := by
  have h (e : Edge G) : ∑ j, bondChange q e j = (D : ℂ)⁻¹ * bondDelta e q :=
    leg_pair e (q e.val.1 (edgeLeftIncident e)) (q e.val.2 (edgeRightIncident e))
  simp_rw [group_legs]
  rw [← Fintype.prod_sum (bondChange q)]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]

theorem contract_coefficients (M : SiteOperators G D) :
    contract (coefficients M) = doubleContraction M / (D : ℂ) ^ Fintype.card (Edge G) := by
  simp only [contract, coefficients, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, ← delta_network M, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_mul, sum_legs, mul_assoc]

theorem normalized_coefficients (M : SiteOperators G D) :
    (contract (coefficients M)).re = normalizedContraction M := by
  rw [contract_coefficients, normalizedContraction]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
