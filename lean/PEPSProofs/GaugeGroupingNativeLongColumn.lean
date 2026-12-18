import PEPSProofs.GaugeGroupingNativeRectangleReference
import PEPSProofs.GaugeGroupingNormalColumn

/-! The actual native tensor agrees with the ordinary-column model throughout the corridor. -/

open TNLean.PEPS ManyBody Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

private theorem boundarySiteTensor_longColumn {p d w s : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (x : Fin w) (y : Fin (4*s+7))
    (hx : boundaryWirePosition s x = none) (hy : boundaryWirePosition s y ≠ none)
    (q : Fin 4 → Fin d) (σ : Fin p) :
    boundaryReferenceSiteTensor hp s (x,y) q σ = longColumnSiteTensor hp s x y q σ := by
  classical
  unfold boundaryReferenceSiteTensor longColumnSiteTensor
  dsimp only
  rw [hx, ite_eq_right hy]
  let V := boundaryWirePosition s y
  let C := boundaryWireConstraint hp (4*s+7) x.val 0 V σ (q 2) (q 0)
  let E := boundaryWireEmits (4*s+7) x.val 0 V
  let H := q 1 = 0 ∧ q 3 = 0 ∧ C ∧ (¬ E → σ = 0)
  have he : (boundaryWireConstraint hp w y.val 1 (none : Option (Bool × Fin (2*s))) σ (q 3) (q 1) ∧ C ∧
      ((¬ boundaryWireEmits w y.val 1 (none : Option (Bool × Fin (2*s))) ∧ ¬ E) → σ = 0)) ↔ H := by
    change (q 3 = 0 ∧ q 1 = 0) ∧ C ∧ ((¬ False ∧ ¬ E) → σ = 0) ↔ H
    simp only [not_false_eq_true, true_and, H]
    tauto
  by_cases hh : H
  · rw [ite_eq_left (he.mpr hh), ite_eq_left hh]
  · rw [ite_eq_right (fun h ↦ hh (he.mp h)), ite_eq_right hh]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

set_option maxHeartbeats 1500000 in
/-- In every corridor column the top and bottom strips are the two vertical
digit encoders; the middle seven rows are the ordinary three horizontal tracks. -/
theorem nativeGaugeRectangleReference_eq_longColumn {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (x : Fin (nativeGaugeReferenceWidth s l c r))
    (hleft : 2*s+6*l ≤ x.val) (hright : x.val < 2*s+6*l+(c+1)) (y : Fin (4*s+7))
    (q : Fin 4 → Fin d) (σ : Fin p) :
    let F := rectangleWireGridSiteEquiv hx hy
    let v := (F (x,y)).val
    nativeGaugeRectangleReference hL hp s hx hy left right v
      (q ∘ (torusIncidentLegEquiv v).symm) σ = longColumnSiteTensor hp s x y q σ := by
  classical
  intro F v
  let w := nativeGaugeReferenceWidth s l c r
  have hw : w = 4*s + (6*l + (c+1)) + 6*r := rfl
  have hfit : a+2*s+6*l+(c+1) ≤ L := by unfold nativeGaugeReferenceWidth at hx; omega
  have hy' : b+2*s+7 ≤ L := by omega
  have hX : boundaryWirePosition s x = none := (boundaryWirePosition_eq_none_iff x).mpr
    ⟨by omega, by change 2*s ≤ w-1-x.val; omega⟩
  have hd (v : TorusVertex L L) : (fun i ↦ (q ∘ (torusIncidentLegEquiv v).symm)
      (torusIncidentLeg v i)) = q := funext fun i ↦
    congrArg q ((torusIncidentLegEquiv v).symm_apply_apply i)
  by_cases hY : boundaryWirePosition s y = none
  · obtain ⟨hy₁,hy₂⟩ := (boundaryWirePosition_eq_none_iff y).mp hY
    let z : Fin (c+1) × Fin 7 := (⟨x.val-(2*s+6*l),by omega⟩,⟨y.val-2*s,by omega⟩)
    let W := rectangleWireGridSiteEquiv hfit hy'
    have hv : (W z).val = v := by
      obtain ⟨h₁,h₂⟩ := rectangleWireGridSite_val hx hy (x,y)
      obtain ⟨h₃,h₄⟩ := rectangleWireGridSite_val hfit hy' z
      apply Prod.ext <;> apply ZMod.val_injective
      · change ((rectangleWireGridSite _ _ _ _) z).1.val = _
        rw [h₃]
        change a+2*s+6*l+z.1.val = ((rectangleWireGridSite _ _ _ _) (x,y)).1.val
        rw [h₁]
        dsimp [z]
        omega
      · change ((rectangleWireGridSite _ _ _ _) z).2.val = _
        rw [h₄]
        change b+2*s+z.2.val = ((rectangleWireGridSite _ _ _ _) (x,y)).2.val
        rw [h₂]
        dsimp [z]
        omega
    have hrow : z.2 ∈ Set.range gateTrackRow ↔ y ∈ Set.range (longColumnTrackRow s) := by
      constructor
      · rintro ⟨i,hi⟩
        refine ⟨i,Fin.ext ?_⟩
        have hh := congrArg Fin.val hi
        change (gateTrackRow i).val = y.val-2*s at hh
        change 2*s+(gateTrackRow i).val = y.val
        omega
      · rintro ⟨i,hi⟩
        refine ⟨i,Fin.ext ?_⟩
        have hh := congrArg Fin.val hi
        change 2*s+(gateTrackRow i).val = y.val at hh
        change (gateTrackRow i).val = y.val-2*s
        omega
    rw [← hv, nativeGaugeRectangleReference_eq_corridor hL hp s hx hy left right _ (W z).property]
    unfold nativeCorridorTensor
    rw [dite_eq_left (W z).property]
    rw [show (⟨(W z).val,_⟩ : {v : TorusVertex L L // v ∈
      torusContiguousRectangle (a+2*s+6*l) (b+2*s) (c+1) 7}) = W z from rfl, W.symm_apply_apply]
    rw [hd]
    unfold longColumnSiteTensor corridorReferenceSiteTensor
    dsimp only
    rw [ite_eq_left hY]
    apply ite_congr
    · simp only [hrow]
    · intro
      rfl
    · intro
      rfl
  · have hv : v ∈ gaugeReferenceShell a b (4*s+7) w s :=
      (rectangleWireGridSite_mem_shell hx hy (by omega) (by omega) (x,y)).mpr (Or.inr hY)
    rw [nativeGaugeRectangleReference_eq_shell hL hp s hx hy left right _ hv,
      nativeReferenceShellTensor_chart hp s hx hy (x,y)]
    unfold nativeBoundaryReferenceSiteTensor
    rw [hd]
    exact boundarySiteTensor_longColumn hp x y hX hY q σ

end PEPSProofs.GaugeGrouping
