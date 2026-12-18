import PEPSProofs.GaugeGroupingEndpointNativeEvaluation
import PEPSProofs.GaugeGroupingTrackRankOne

/-! Exact zero-boundary core output from opposite endpoint words and the three recorded wires. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

private theorem matrix_track_coeff {I J U : Type*} [Fintype I] [Zero I]
    (M N C : Matrix I I ℂ) (P : Matrix J I ℂ) (Q : Matrix U I ℂ) (j : J) (u : U)
    (hM : ∀ x, M x 0 = P j x) (hN : ∀ x, N 0 x = Q u x) :
    (N * (C*M)) 0 0 = ((Q * (C * Pᵀ)) : Matrix U J ℂ) u j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hN y, Matrix.mul_apply, Matrix.mul_apply]
  apply congrArg (Q u y * ·)
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (C y x * ·) (hM x)

set_option maxHeartbeats 2000000 in
open Classical in
/-- For every physical configuration of the actual core, the open zero-boundary
coefficient is its recorded endpoint matrix entry, with the corridor output fixed
to zero. This includes coherent wires by taking the identity record matrices. -/
theorem nativeCore_endpointCoefficient {p d a b k t c : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 2 ≤ p) (ha : 0 < a) (hy : b+7 ≤ L) (h₇ : 7 < L)
    (hx : a+(6*endpointWordLength p d k+(c+1))+6*endpointWordLength p d t < L)
    (g : Fin k → GateTileInstruction d) (q : Fin t → GateTileInstruction d)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (cut : Fin 3 → Fin c) :
    let n := 6*endpointWordLength p d k
    let m := 6*endpointWordLength p d t
    let R : Region (L := L) := torusContiguousRectangle a b n 7
    let S : Region (L := L) := torusContiguousRectangle (a+n) b (c+1) 7
    let Q : Region (L := L) := torusContiguousRectangle (a+(n+(c+1))) b m 7
    let U : Region (L := L) := torusContiguousRectangle a b (n+(c+1)+m) 7
    (∀ v ∈ R, A v = nativePhysicalGateStripTensor hL a b (nativeEndpointWord (by omega) true true g) v) →
    (∀ v ∈ S, A v = nativeCorridorTensor (show a+n+(c+1) ≤ L by omega) hy v) →
    (∀ v ∈ Q, A v = nativePhysicalGateStripTensor hL (a+(n+(c+1))) b (nativeEndpointWord (by omega) false false q) v) →
    (∀ e, (¬ ∃ i, e = (nativeCorridorInternalBond (show a+n+(c+1) ≤ L by omega) hy i (cut i)).val) → K e = 1) →
    (∀ j : Fin 7, K (gaugeRectangleSeamEdge a b n j) = 1) →
    (∀ j : Fin 7, K (gaugeRectangleSeamEdge a b (n+(c+1)) j) = 1) →
    ∀ (σ : Sites U → Fin p),
    let σR := restrictNativePhysical (show R ⊆ U from by
      intro v hv
      change v ∈ torusContiguousRectangle a b (n+(c+1)+m) 7
      rw [← gaugeRectangle_union a b (n+(c+1)) m 7, ← gaugeRectangle_union a b n (c+1) 7]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)) σ
    let σS := restrictNativePhysical (show S ⊆ U from by
      intro v hv
      change v ∈ torusContiguousRectangle a b (n+(c+1)+m) 7
      rw [← gaugeRectangle_union a b (n+(c+1)) m 7, ← gaugeRectangle_union a b n (c+1) 7]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)) σ
    let σQ := restrictNativePhysical (show Q ⊆ U from by
      intro v hv
      change v ∈ torusContiguousRectangle a b (n+(c+1)+m) 7
      rw [← gaugeRectangle_union]
      exact Finset.mem_union_right _ hv) σ
    let P := nativeEndpointPhysicalMatrix hL (show a+n<L by omega) hy hp true true g
    let O := nativeEndpointPhysicalMatrix hL hx hy hp false false q
    let D := trackMatrixProduct (fun i ↦ K (nativeCorridorInternalBond
      (show a+n+(c+1) ≤ L by omega) hy i (cut i)).val)
    graphOpenInsertedRegion U (fun e ↦ K e.val) A (fun _ ↦ 0) σ =
      if σS = fun _ ↦ 0 then
        ((O * (D * Pᵀ)) : Matrix (Sites Q → Fin p) (Sites R → Fin p) ℂ) σQ σR
      else 0 := by
  classical
  intro n m R S Q U hR hS hQ hK hleft hright σ σR σS σQ P O D
  let M := nativePhysicalStripEffective hL (show a+n<L by omega) hy (nativeEndpointWord (by omega) true true g) σR
  let N := nativePhysicalStripEffective hL hx hy (nativeEndpointWord (by omega) false false q) σQ
  have hn : 0 < n := by unfold n endpointWordLength; omega
  have hm : 0 < m := by unfold m endpointWordLength; omega
  have hkR (e : Edge (torusGraph L L)) (he : e.val.1 ∈ R) (_ : e.val.2 ∈ R) : K e = 1 := by
    apply hK
    rintro ⟨i,hi⟩
    have hes : e.val.1 ∈ S := hi ▸ (nativeCorridorInternalBond (show a+n+(c+1) ≤ L by omega) hy i (cut i)).property.1
    exact Finset.disjoint_left.mp (gaugeRectangle_disjoint (L := L) (a := a) (b := b) (n := n)
      (m := c+1) (h := 7)) he hes
  have hkQ (e : Edge (torusGraph L L)) (he : e.val.1 ∈ Q) (_ : e.val.2 ∈ Q) : K e = 1 := by
    apply hK
    rintro ⟨i,hi⟩
    have hes : e.val.1 ∈ S := hi ▸ (nativeCorridorInternalBond (show a+n+(c+1) ≤ L by omega) hy i (cut i)).property.1
    rw [mem_torusContiguousRectangle] at he hes
    omega
  have hM := insertedTrackImplementation_nativePhysicalStrip_pos hL ha
    (show 0 < endpointWordLength p d k by unfold endpointWordLength; omega) (show a+n<L by omega) hy
    (nativeEndpointWord (by omega) true true g) K A σR hR hkR
  have hN := insertedTrackImplementation_nativePhysicalStrip_pos hL (show 0 < a+(n+(c+1)) by omega)
    (show 0 < endpointWordLength p d t by unfold endpointWordLength; omega) hx hy
    (nativeEndpointWord (by omega) false false q) K A σQ hQ hkQ
  have hfull := nativeCore_insertedTrackProduct ha hn hm hx hy h₇ K A hS cut hK M N hleft hright σ hM hN
    (fun _ ↦ 0) (fun _ _ ↦ rfl)
  let F : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ := fun y x ↦ if σS = fun _ ↦ 0 then D y x else 0
  change graphOpenInsertedRegion U (fun e ↦ K e.val) A (fun _ ↦ 0) σ = (N * (F*M)) 0 0 at hfull
  rw [hfull]
  by_cases hc : σS = (fun _ ↦ 0)
  · have he : F = D := by ext y x; exact ite_eq_left hc
    rw [he, ite_eq_left hc]
    exact matrix_track_coeff M N D P O σR σQ
      (nativeEndpoint_reverse_effective hL (show a+n<L by omega) hy hp true g σR)
      (nativeEndpoint_forward_effective hL hx hy hp false q σQ)
  · have he : F = 0 := by ext y x; exact ite_eq_right hc
    rw [he, zero_mul, mul_zero, Matrix.zero_apply, ite_eq_right hc]

end PEPSProofs.GaugeGrouping
