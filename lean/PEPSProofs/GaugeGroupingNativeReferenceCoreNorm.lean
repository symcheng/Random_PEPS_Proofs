import PEPSProofs.GaugeGroupingNativeEndpointCore
import PEPSProofs.GaugeGroupingNativeRectangleReference
import PEPSProofs.GaugeGroupingEndpointSandwich
import PEPSProofs.GaugeGroupingCoreOutputNorm
import PEPSProofs.GaugeGroupingCorePhysicalCoordinates

/-! The actual reference core norm is the manuscript's finite three-wire matrix norm. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

private theorem corridor_seamIdentity {d a b n c m : ℕ}
    (hn : 0 < n) (hx : a+(n+(c+1))+m < L) (hy : b+7 ≤ L)
    (cut : Fin 3 → Fin c) (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, (¬ ∃ i, e = (nativeCorridorInternalBond
      (show a+n+(c+1) ≤ L by omega) hy i (cut i)).val) → K e = 1) :
    (∀ j : Fin 7, K (gaugeRectangleSeamEdge a b n j) = 1) ∧
      (∀ j : Fin 7, K (gaugeRectangleSeamEdge a b (n+(c+1)) j) = 1) := by
  have hoff {t : ℕ} (ht : a+t-1 < a+n ∨ a+n+c ≤ a+t-1) (htL : a+t-1<L) (j : Fin 7) :
      K (gaugeRectangleSeamEdge a b t j) = 1 := by
    apply hK
    rintro ⟨i,hi⟩
    have hi' := (cut i).isLt
    have he : (torusRightEdge (((a+t-1 : ℕ) : ZMod L), ((b+j.val : ℕ) : ZMod L))) =
        (torusRightEdge (((a+n+(cut i).val : ℕ) : ZMod L), ((b+(gateTrackRow i).val : ℕ) : ZMod L))) := hi
    have hxy := torusRightEdge_injective he
    have hv := congrArg (fun z : TorusVertex L L ↦ z.1.val) hxy
    change (((a+t-1 : ℕ) : ZMod L)).val = (((a+n+(cut i).val : ℕ) : ZMod L)).val at hv
    rw [ZMod.val_natCast_of_lt htL, ZMod.val_natCast_of_lt (show a+n+(cut i).val<L by omega)] at hv
    omega
  exact ⟨hoff (Or.inl (by omega)) (by omega), hoff (Or.inr (by omega)) (by omega)⟩

set_option maxHeartbeats 2300000 in
/-- For every interior bond matrix selection supported on the three wire cuts,
the exact core vector has the Frobenius norm of the corresponding separator
endpoint sandwich. The physical digit registers and zero spectators preserve this norm. -/
theorem nativeGaugeReferenceCore_norm {p d a b k t c : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 2 ≤ p) (hd : 2 ≤ d)
    (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (g : Fin k → GateTileInstruction d) (q : Fin t → GateTileInstruction d)
    (hg : gateStripProduct k g = Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
      (separatorUnitaryMatrix U))
    (hq : gateStripProduct t q = Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
      ((separatorUnitaryMatrix U).map star))
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ) (cut : Fin 3 → Fin c) :
    let s := Nat.clog p d
    let l := endpointWordLength p d k
    let r := endpointWordLength p d t
    let w := nativeGaugeReferenceWidth s l c r
    ∀ (hx : a+w ≤ L) (hy : b+(4*s+7) ≤ L),
    let a' := a+2*s
    let b' := b+2*s
    let M := torusContiguousRectangle a' b' (6*l+(c+1)+6*r) 7
    let A := nativeGaugeRectangleReference hL (by omega) s hx hy
      (nativeEndpointWord (by omega) true true g) (nativeEndpointWord (by omega) false false q)
    let bonds (i : Fin 3) := (nativeCorridorInternalBond
      (show a'+6*l+(c+1) ≤ L by unfold w nativeGaugeReferenceWidth at hx; omega)
      (show b'+7 ≤ L by omega) i (cut i)).val
    (∀ e, (¬ ∃ i, e = bonds i) → K e = 1) →
    let ξ : EuclideanSpace ℂ (Sites (L := L) M → Fin p) := WithLp.toLp 2
      (fun σ ↦ graphOpenInsertedRegion M (fun e ↦ K e.val) A (fun _ ↦ 0) σ)
    ‖ξ‖ = ‖leftEndpointMatrix U *
      Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm
        (trackMatrixProduct (K ∘ bonds))ᵀ * rightEndpointMatrix U‖ := by
  classical
  intro s l r w hx hy a' b' M A bonds hK ξ
  let n := 6*l
  let m := 6*r
  have hl : 0 < l := by unfold l endpointWordLength; omega
  have hr : 0 < r := by unfold r endpointWordLength; omega
  have hn : 0 < n := by unfold n; omega
  have hm : 0 < m := by unfold m; omega
  have hs : 0 < s := by
    exact Nat.clog_pos (by omega : 1 < p) (by omega : 1 < d)
  have hfit : a'+(n+(c+1))+m < L := by
    unfold w nativeGaugeReferenceWidth at hx
    dsimp [a', n, m]
    omega
  have hb : b'+7 ≤ L := by dsimp [b']; omega
  have h₇ : 7 < L := by omega
  let R : Region (L := L) := torusContiguousRectangle a' b' n 7
  let S : Region (L := L) := torusContiguousRectangle (a'+n) b' (c+1) 7
  let Q : Region (L := L) := torusContiguousRectangle (a'+(n+(c+1))) b' m 7
  have hdRS : Disjoint R S := gaugeRectangle_disjoint
  have hdRQ : Disjoint (R∪S) Q := by
    change Disjoint (torusContiguousRectangle a' b' n 7 ∪ torusContiguousRectangle (a'+n) b' (c+1) 7) Q
    rw [gaugeRectangle_union]
    exact gaugeRectangle_disjoint
  have hM : (R∪S)∪Q = M := by
    change (torusContiguousRectangle a' b' n 7 ∪ torusContiguousRectangle (a'+n) b' (c+1) 7) ∪ Q = _
    rw [gaugeRectangle_union, gaugeRectangle_union]
  let F := threeRegionPhysicalSplit (P := Fin p) hM hdRS hdRQ
  let EA := boundaryDigitsSiteEmbedding hp (nativeEndpointDigitCenters hL (show a'+n<L by omega) hb (by omega) true true g)
  let EB := boundaryDigitsSiteEmbedding hp (nativeEndpointDigitCenters hL hfit hb (by omega) false false q)
  let P := nativeEndpointPhysicalMatrix hL (show a'+n<L by omega) hb hp true true g
  let O := nativeEndpointPhysicalMatrix hL hfit hb hp false false q
  let D := trackMatrixProduct (K ∘ bonds)
  have hR (v : TorusVertex L L) (hv : v ∈ R) :
      A v = nativePhysicalGateStripTensor hL a' b' (nativeEndpointWord (by omega) true true g) v :=
    nativeGaugeRectangleReference_eq_left hL (by omega) s hx hy _ _ v hv
  have hS (v : TorusVertex L L) (hv : v ∈ S) :
      A v = nativeCorridorTensor (show a'+n+(c+1) ≤ L by omega) hb v :=
    nativeGaugeRectangleReference_eq_corridor hL (by omega) s hx hy _ _ v hv
  have hQ (v : TorusVertex L L) (hv : v ∈ Q) :
      A v = nativePhysicalGateStripTensor hL (a'+(n+(c+1))) b'
        (nativeEndpointWord (by omega) false false q) v :=
    nativeGaugeRectangleReference_eq_right hL (by omega) s hx hy _ _ v hv
  obtain ⟨hleft,hright⟩ := corridor_seamIdentity hn hfit hb cut K hK
  have hξ : ξ = WithLp.toLp 2 (fun σ : Sites M → Fin p ↦
      if (F σ).2.1 = (fun _ ↦ 0) then ((O * (D * Pᵀ)) : Matrix (Sites Q → Fin p) (Sites R → Fin p) ℂ)
        (F σ).2.2 (F σ).1 else 0) := by
    unfold ξ
    apply congrArg (WithLp.toLp 2)
    funext σ
    have ht := nativeCore_endpointCoefficient hL hp (show 0 < a' by dsimp [a']; omega) hb h₇
      hfit g q K A cut hR hS hQ hK hleft hright σ
    unfold F
    rw [threeRegionPhysicalSplit_apply hM hdRS hdRQ]
    exact ht
  have hP : P = Matrix.basisInclusion EA *
      Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) (leftEndpointMatrix U) := by
    unfold P nativeEndpointPhysicalMatrix
    rw [Matrix.mul_assoc, leftEndpointTrackMatrix U g hg]
  have hO : O = Matrix.basisInclusion EB *
      (Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) (rightEndpointMatrix U))ᵀ := by
    unfold O nativeEndpointPhysicalMatrix
    rw [Matrix.mul_assoc, rightEndpointTrackMatrix U q hq]
  rw [hξ, norm_coreOutput_eq_frobenius F (fun _ ↦ 0)]
  rw [hP,hO,endpointDigitSandwich_eq, frobenius_norm_basisInclusion_sandwich,
    frobenius_norm_reindex_eq, Matrix.frobenius_norm_transpose]

end PEPSProofs.GaugeGrouping
