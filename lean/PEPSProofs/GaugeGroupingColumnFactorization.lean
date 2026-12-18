import PEPSProofs.GaugeGroupingColumnPortLabels
import PEPSProofs.GaugeGroupingColumnLipschitz

/-! Factor the exact native inserted rectangle into bounded-height column maps. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

/-- The physical outputs and east virtual labels of one column, as functions of the
west virtual labels and the two vertical boundary labels. -/
def gaugeColumnMatrix {p d k : ℕ}
    (A : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (K : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × Fin d × Fin d) ℂ :=
  fun output input ↦
    ∑ V : Fin k → Fin d × Fin d,
      (∏ j, K j (V j).1 (V j).2) *
      ∏ y : Fin (k+1),
        A y ![Fin.lastCases input.2.2 (fun j ↦ (V j).2) y, output.1 y,
          Fin.cases input.2.1 (fun j ↦ (V j).1) y, input.1 y] (output.2 y)

/-- Compose columns over the paired horizontal labels. Matrix factors occur on the
seams independently of the vertical matrices within each column. -/
def gaugeColumnNetwork {p d k n : ℕ}
    (A : Fin (n+1) → Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (KH : Fin n × Fin (k+1) → Matrix (Fin d) (Fin d) ℂ)
    (KV : Fin (n+1) × Fin k → Matrix (Fin d) (Fin d) ℂ)
    (θ : RectangleBoundaryLeg (k+1) (n+1) → Fin d)
    (σ : Fin (n+1) → Fin (k+1) → Fin p) : ℂ :=
  ∑ H : Fin n × Fin (k+1) → Fin d × Fin d,
    (∏ e, KH e (H e).1 (H e).2) *
    ∏ x : Fin (n+1), gaugeColumnMatrix (A x) (fun j ↦ KV (x,j))
      ((fun y ↦ Fin.lastCases (θ (.inl (true,y))) (fun j ↦ (H (j,y)).2) x), σ x)
      ((fun y ↦ Fin.cases (θ (.inl (false,y))) (fun j ↦ (H (j,y)).1) x), θ (.inr (false,x)), θ (.inr (true,x)))

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Internal (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // e.val.1 ∈ R ∧ e.val.2 ∈ R}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

set_option maxHeartbeats 2200000 in
/-- The horizontal interfaces and the column maps reproduce every coefficient
of the native open tensor network, including arbitrary bond insertions. -/
theorem graphOpenInsertedRegion_eq_gaugeColumnNetwork {p d a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ) :
    let R : Region (L := L) := torusContiguousRectangle a b (n+1) (k+1)
    let F := rectangleWireGridSiteEquiv hx hy
    let I := rectangleInternalBondEquiv hx hy hn hk
    let B := nativeRectangleBoundaryLegEquiv a b (k+1) (n+1) (by omega) (by omega) hx hy hn hk
    ∀ (K : Internal R → Matrix (Fin d) (Fin d) ℂ) (θ : Boundary R → Fin d) (σ : Sites R → Fin p),
    graphOpenInsertedRegion R K A θ σ =
      gaugeColumnNetwork (fun x y labels s ↦ A (F (x,y)).val
        (labels ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) s)
        (fun e ↦ K (I (.inl e))) (fun e ↦ K (I (.inr e))) (θ ∘ B) (fun x y ↦ σ (F (x,y))) := by
  classical
  intro R F I B K θ σ
  let D := Fin d × Fin d
  let HH := Fin n × Fin (k+1)
  let VV := Fin (n+1) × Fin k
  let E : (Internal R → D) ≃ ((HH → D) × (Fin (n+1) → Fin k → D)) :=
    ((I.symm.arrowCongr (Equiv.refl D)).trans
      ((Equiv.sumArrowEquivProdArrow HH VV D).trans
        ((Equiv.refl (HH → D)).prodCongr (Equiv.curry _ _ _))))
  unfold graphOpenInsertedRegion gaugeColumnNetwork
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hH (V : Fin (n+1) → Fin k → D) (f : HH) : E.symm (H,V) (I (.inl f)) = H f := by
    change Sum.elim H (fun t : VV ↦ V t.1 t.2) (I.symm (I (.inl f))) = _
    rw [I.symm_apply_apply]
    rfl
  have hV (V : Fin (n+1) → Fin k → D) (f : VV) : E.symm (H,V) (I (.inr f)) = V f.1 f.2 := by
    change Sum.elim H (fun t : VV ↦ V t.1 t.2) (I.symm (I (.inr f))) = _
    rw [I.symm_apply_apply]
    rfl
  have hprod (V : Fin (n+1) → Fin k → D) :
      (∏ e : Internal R, K e (E.symm (H,V) e).1 (E.symm (H,V) e).2) =
        (∏ e : HH, K (I (.inl e)) (H e).1 (H e).2) *
        ∏ x : Fin (n+1), ∏ j : Fin k, K (I (.inr (x,j))) (V x j).1 (V x j).2 := by
    rw [← I.prod_comp, Fintype.prod_sum_type]
    simp only [hH, hV]
    congr 1
    exact Fintype.prod_prod_type _
  simp_rw [hprod, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp only [gaugeColumnMatrix]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [← F.prod_comp, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
  apply congrArg (fun u ↦ A (F (x,y)).val u (σ (F (x,y))))
  funext e
  let i := (torusIncidentLegEquiv (F (x,y)).val).symm e
  have he : torusIncidentLeg (F (x,y)).val i = e := (torusIncidentLegEquiv (F (x,y)).val).apply_symm_apply e
  rw [← he]
  have h := rectangularColumnPortLabels_native hx hy hn hk (E.symm (H,V)) θ x y i
  calc
    _ = _ := h
    _ = _ := by
      change rectangularColumnPortLabels (θ ∘ B) (fun f ↦ E.symm (H,V) (I (.inl f)))
        (fun f ↦ E.symm (H,V) (I (.inr f))) x y i = _
      rw [funext (hH V), funext (hV V), Function.comp_apply]
      rw [show (torusIncidentLegEquiv (F (x,y)).val).symm (torusIncidentLeg (F (x,y)).val i) = i from
        (torusIncidentLegEquiv (F (x,y)).val).symm_apply_apply i]
      rfl

end PEPSProofs.GaugeGrouping
