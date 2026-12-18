import PEPSProofs.GaugeGroupingCoarseRecords
import PEPSProofs.GraphPartial
import TNLean.PEPS.FundamentalTheorem.GaugeAction

/-! The literal TNLean ket gauges and the project's retained bond insertions. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.GaugeGrouping

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {D p : ℕ}

private def nativeSiteTensor (A : (v : V) → (IncidentEdge Γ v → Fin D) → Fin p → ℂ) :
    Tensor Γ p := siteRowsTensor (fun v s η ↦ A v η s)

/-- Put the specified gauge on the head and the matching inverse on the tail,
in TNLean's literal virtual-leg action. -/
def nativeGaugeTensor
    (G : Edge Γ → (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (A : (v : V) → (IncidentEdge Γ v → Fin D) → Fin p → ℂ) : Tensor Γ p :=
  applyGauge (nativeSiteTensor A) (fun e ↦ (G e)⁻¹)

/-- Applying the literal virtual gauges leaves every physical coefficient unchanged. -/
theorem nativeGaugeTensor_stateCoeff (G : Edge Γ → (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (A : (v : V) → (IncidentEdge Γ v → Fin D) → Fin p → ℂ) (σ : V → Fin p) :
    stateCoeff (nativeGaugeTensor G A) σ = graphBondNetwork A σ :=
  applyGauge_stateCoeff (nativeSiteTensor A) (fun e ↦ (G e)⁻¹) σ

set_option maxHeartbeats 800000 in
/-- Inserting a matrix between the gauged ends is exactly conjugating that matrix
in the original native contraction, simultaneously on every edge. -/
theorem graphInsertedBondNetwork_nativeGaugeTensor
    (G : Edge Γ → (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (K : Edge Γ → Matrix (Fin D) (Fin D) ℂ)
    (A : (v : V) → (IncidentEdge Γ v → Fin D) → Fin p → ℂ) (σ : V → Fin p) :
    graphInsertedBondNetwork K (nativeGaugeTensor G A).component σ =
      graphInsertedBondNetwork (fun e ↦ (G e).val * K e * (G e).inv) A σ := by
  classical
  let T := nativeSiteTensor A
  let X (e : Edge Γ) : GL (Fin (T.bondDim e)) ℂ := (G e)⁻¹
  let J := Edge Γ → Fin D × Fin D
  let E : OpenLocalConfig (G := Γ) T ≃ J := graphSiteBondEndpointEquiv (Γ := Γ) (X := Fin D)
  let M (ζ ξ : J) (v : V) (ie : IncidentEdge Γ v) :=
    edgeGaugeAt T X v ie (E.symm ζ v ie) (E.symm ξ v ie)
  let C (ξ : J) := ∏ v, A v (E.symm ξ v) (σ v)
  have hprod (ζ : J) :
      (∏ v, (nativeGaugeTensor G A).component v (E.symm ζ v) (σ v)) =
        ∑ ξ : J, (∏ v, ∏ ie : IncidentEdge Γ v, M ζ ξ v ie) * C ξ := by
    change (∏ v, gaugeVertex T X v (E.symm ζ v) (σ v)) = _
    rw [prod_gaugeVertex_eq_sum_local_open T X]
    rw [← E.symm.sum_comp]
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.prod_mul_distrib
  have hlocal (ζ ξ : J) :
      (∏ v, ∏ ie : IncidentEdge Γ v, M ζ ξ v ie) =
        ∏ e : Edge Γ, (G e).inv (ζ e).2 (ξ e).2 * (G e).val (ξ e).1 (ζ e).1 := by
    rw [prod_incident_eq_prod_edge]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have htail (z : J) : E.symm z e.val.1 (edgeLeftIncident e) = (z e).2 :=
      graphSiteBondEndpointEquiv_symm_tail z e
    have hhead (z : J) : E.symm z e.val.2 (edgeRightIncident e) = (z e).1 :=
      graphSiteBondEndpointEquiv_symm_head z e
    simp only [M, X, edgeGaugeAt, edgeLeftIncident, edgeRightIncident, Subtype.coe_mk,
      ite_true, ite_eq_right (ne_of_lt e.property.1), transpose_apply]
    change (G e).inv (E.symm ζ e.val.1 (edgeLeftIncident e)) (E.symm ξ e.val.1 (edgeLeftIncident e)) *
      ((G e)⁻¹⁻¹).val (E.symm ξ e.val.2 (edgeRightIncident e)) (E.symm ζ e.val.2 (edgeRightIncident e)) = _
    rw [htail ζ, htail ξ, hhead ξ, hhead ζ, inv_inv]
  have hsum (ξ : J) :
      (∑ ζ : J, (∏ e, K e (ζ e).1 (ζ e).2) * (∏ v, ∏ ie, M ζ ξ v ie)) =
        ∏ e : Edge Γ, ((G e).val * K e * (G e).inv) (ξ e).1 (ξ e).2 := by
    let W (e : Edge Γ) (z : Fin D × Fin D) := K e z.1 z.2 *
      ((G e).inv z.2 (ξ e).2 * (G e).val (ξ e).1 z.1)
    calc
      _ = ∑ ζ : J, ∏ e, W e (ζ e) := by simp_rw [hlocal, ← Finset.prod_mul_distrib]; rfl
      _ = ∏ e, ∑ z, W e z := (Fintype.prod_sum W).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by unfold W; ring
  unfold graphInsertedBondNetwork
  change (∑ ζ : J, (∏ e, K e (ζ e).1 (ζ e).2) *
    (∏ v, (nativeGaugeTensor G A).component v (E.symm ζ v) (σ v))) = _
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hsum]
  rfl

/-- Fixing actual post-gauge crossing labels inserts the corresponding oblique
rank-one projectors in the original tensor. -/
theorem nativeGaugeAmplitude_eq_literal (G : Edge Γ → (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (S : Finset (Edge Γ)) (A : (v : V) → (IncidentEdge Γ v → Fin D) → Fin p → ℂ)
    (j : (e : S) → Fin D) (σ : V → Fin p) :
    nativeGaugeAmplitude G S A j σ =
      graphInsertedBondNetwork (selectedGaugeProjectors (fun _ ↦ 1) S j) (nativeGaugeTensor G A).component σ := by
  rw [graphInsertedBondNetwork_nativeGaugeTensor]
  unfold nativeGaugeAmplitude
  congr 1
  funext e
  by_cases he : e ∈ S
  · simp [selectedGaugeProjectors, gaugeCoordinateProjection, he]
  · simp [selectedGaugeProjectors, he]

end PEPSProofs.GaugeGrouping
