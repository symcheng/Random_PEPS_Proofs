import PEPSProofs.ReadoutWickEdge
import TNLean.PEPS.FundamentalTheorem.GaugeAction

/-! Exact virtual-index contraction of a fixed Wick permutation at every vertex. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge edgeLeftIncident edgeRightIncident)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Virtual labels of the two layers are summed over the actual edges of `G`. -/
def wickGraphVirtualSum (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (σ : V → Equiv.Perm J) : ℂ := by
  classical
  exact ∑ a : Edge G → J → Fin D, ∑ b : Edge G → J → Fin D,
    ∏ v, wickMatchingWeight (fun j (ie : IncidentEdge G v) ↦ a ie.val j)
      (fun j (ie : IncidentEdge G v) ↦ b ie.val j) (σ v)

private theorem wickDelta_fun {K A : Type*} [Fintype K] [DecidableEq A] [DecidableEq (K → A)]
    (x y : K → A) : wickDelta x y = ∏ k, wickDelta (x k) (y k) := by
  classical
  simp only [wickDelta, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

omit [DecidableEq J] in
private theorem wickMatchingWeight_incident {D : ℕ} (σ : V → Equiv.Perm J)
    (a b : Edge G → J → Fin D) :
    (∏ v, wickMatchingWeight (fun j (ie : IncidentEdge G v) ↦ a ie.val j)
      (fun j (ie : IncidentEdge G v) ↦ b ie.val j) (σ v)) =
    ∏ e : Edge G, wickMatchingWeight (a e) (b e) (σ e.val.1) *
      wickMatchingWeight (a e) (b e) (σ e.val.2) := by
  classical
  calc
    _ = ∏ v : V, ∏ ie : IncidentEdge G v, wickMatchingWeight (a ie.val) (b ie.val) (σ v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      unfold wickMatchingWeight
      calc
        _ = ∏ j, ∏ ie : IncidentEdge G v, wickDelta (a ie.val j) (b ie.val (σ v j)) := by
          exact Finset.prod_congr rfl fun j _ ↦ wickDelta_fun _ _
        _ = _ := Finset.prod_comm
    _ = _ := TNLean.PEPS.prod_incident_eq_prod_edge
      (fun v ie ↦ wickMatchingWeight (a ie.val) (b ie.val) (σ v))

/-- The virtual sum of a permutation field separates into independent edge sums. -/
theorem wickGraphVirtualSum_eq_prod_bonds (D : ℕ) (σ : V → Equiv.Perm J) :
    wickGraphVirtualSum G D σ = ∏ e : Edge G, wickBondWeightSum D (σ e.val.1) (σ e.val.2) := by
  classical
  let f (e : Edge G) (ab : (J → Fin D) × (J → Fin D)) : ℂ :=
    wickMatchingWeight ab.1 ab.2 (σ e.val.1) * wickMatchingWeight ab.1 ab.2 (σ e.val.2)
  let labels := Equiv.arrowProdEquivProdArrow (Edge G) (fun _ ↦ J → Fin D) (fun _ ↦ J → Fin D)
  unfold wickGraphVirtualSum
  simp_rw [wickMatchingWeight_incident]
  change (∑ a : Edge G → J → Fin D, ∑ b : Edge G → J → Fin D, ∏ e, f e (a e, b e)) = _
  calc
    _ = ∑ ab : (Edge G → J → Fin D) × (Edge G → J → Fin D),
          ∏ e, f e ((labels.symm ab) e) := (Fintype.sum_prod_type _).symm
    _ = ∑ ab : Edge G → (J → Fin D) × (J → Fin D), ∏ e, f e (ab e) := by
      simpa only [Equiv.symm_apply_apply] using
        (labels.sum_comp (fun ab ↦ ∏ e, f e ((labels.symm ab) e))).symm
    _ = _ := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_congr rfl fun e _ ↦ Fintype.sum_prod_type (f e)

/-- The normalized virtual sum is the exact product of spin weights. -/
theorem wickGraphVirtualSum_eq_prod_normalized_weights {D : ℕ} (hD : 0 < D) (σ : V → Equiv.Perm J) :
    wickGraphVirtualSum G D σ / ((D : ℂ) ^ Fintype.card J) ^ Fintype.card (Edge G) =
      ∏ e : Edge G, (wickSpinEdgeWeight D (σ e.val.1) (σ e.val.2) : ℂ) := by
  classical
  have den : ((D : ℂ) ^ Fintype.card J) ^ Fintype.card (Edge G) =
      ∏ _ : Edge G, (D : ℂ) ^ Fintype.card J := by simp
  rw [wickGraphVirtualSum_eq_prod_bonds, den, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ wickBondWeightSum_eq_normalized_weight hD _ _

theorem wickGraphVirtualSum_eq_prod_spin_weights {D : ℕ} (hD : 0 < D) (σ : V → WickSpin) :
    wickGraphVirtualSum G D σ / ((D : ℂ) ^ 4) ^ Fintype.card (Edge G) =
      ∏ e : Edge G, (wickSpinEdgeWeight D (σ e.val.1) (σ e.val.2) : ℂ) := by
  simpa only [Fintype.card_fin] using wickGraphVirtualSum_eq_prod_normalized_weights hD σ

end PEPSProofs.ReadoutBorn
