import PEPSProofs.GraphPartial
import TNLean.PEPS.TorusGraphBondContraction

/-! Connect the cavity double layer with TNLean's native, directed torus bonds. -/

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusBondNetwork torusIncidentLegEquiv
  torusIncidentLeg torusIncidentFamily graphBondNetwork graphBondNetwork_torusIncidentFamily
  torusEdgeEquiv)

namespace PEPSProofs

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem squareTorus_edge_card : Fintype.card (Edge (torusGraph L L)) = 2 * (L * L) := by
  have h := Fintype.card_congr (torusEdgeEquiv (width := L) (height := L))
  simpa [TorusVertex, two_mul] using h.symm

/-- View ket and bra as one alphabet on each of the four native bonds. -/
noncomputable def torusPairedSite (M : SiteOperators (torusGraph L L) D)
    (v : TorusVertex L L) (q : Fin 4 → Fin D × Fin D) : ℂ :=
  M v (fun e ↦ (q ((torusIncidentLegEquiv v).symm e)).1)
    (fun e ↦ (q ((torusIncidentLegEquiv v).symm e)).2)

noncomputable def torusPairedOperator (M : SiteOperators (torusGraph L L) D)
    (v : TorusVertex L L) (q : (Fin D × Fin D) × (Fin D × Fin D) ×
      (Fin D × Fin D) × (Fin D × Fin D)) : ℂ :=
  torusPairedSite M v ![q.1, q.2.1, q.2.2.1, q.2.2.2]

theorem doubleContraction_eq_torusBondNetwork (M : SiteOperators (torusGraph L L) D) :
    doubleContraction M = torusBondNetwork (torusPairedOperator M) 1 1 := by
  let site : (v : TorusVertex L L) → (Fin 4 → Fin D × Fin D) → Unit → ℂ :=
    fun v q _ ↦ torusPairedSite M v q
  let σ : TorusVertex L L → Unit := fun _ ↦ ()
  have h := graphBondNetwork_torusIncidentFamily site σ
  change graphBondNetwork (torusIncidentFamily site) σ = _ at h
  rw [← show graphBondNetwork (torusIncidentFamily site) σ =
    torusBondNetwork (torusPairedOperator M) 1 1 from h]
  let E := Edge (torusGraph L L)
  let pack : ((E → Fin D) × (E → Fin D)) ≃ (E → Fin D × Fin D) :=
    (Equiv.arrowProdEquivProdArrow E (fun _ ↦ Fin D) (fun _ ↦ Fin D)).symm
  rw [doubleContraction, ← Fintype.sum_prod_type', graphBondNetwork, ← pack.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  have hleg (e) : (torusIncidentLeg v) ((torusIncidentLegEquiv v).symm e) = e :=
    (torusIncidentLegEquiv v).apply_symm_apply e
  simp only [torusIncidentFamily, site, torusPairedSite, hleg]
  rfl

end PEPSProofs
