import PEPSProofs.GaugeGroupingReferenceOpenNorm

/-! Close the local reference certificate for the coherent network and arbitrary invertible gauges. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {p d L : ℕ} [NeZero p] [NeZero d] [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)

set_option maxHeartbeats 2000000 in
/-- The native reference rectangle proves the full recorded Gram comparison with an
arbitrary invertible gauge at any one crossing bond on each of its three tracks. -/
theorem GaugeReferenceCircuit.localCertificate {a b B : ℕ} (g : GaugeReferenceCircuit p d)
    (hp : 2 ≤ p) (hd : 2 ≤ d) (hL : 8 ≤ L)
    (hx : a+g.width B ≤ L) (hy : b+g.height ≤ L) (hw : g.width B < L) (hh : g.height < L)
    (cut : Fin 3 → Fin B) (bonds : Fin 3 ↪ Edge (torusGraph L L))
    (hbonds : ∀ i, bonds i = g.cutBond (L := L) a b i (cut i))
    (G : Edge (torusGraph L L) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    let s := Nat.clog p d
    let l := endpointWordLength p d g.leftLen
    let r := endpointWordLength p d g.rightLen
    let C := gaugeColumnPerturbationConstant p d (4*s+6)
    let w := g.width B
    let R : Region (L := L) := torusContiguousRectangle a b w g.height
    let A₀ := g.referenceTensor hL hp hx hy
    Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) *
        (w*(C*u)*(2*C)^(4*s+6*l+6*r)*(1+C*u)^w) ≤ g.γ^2/4 →
    (∀ v ∈ R, ∀ q σ, ‖A v q σ - A₀ v q σ‖ ≤ u) →
    (2 : ℂ) • ((regionalPhysicalMatrix R (fun _ ↦ 1) A)ᴴ * regionalPhysicalMatrix R (fun _ ↦ 1) A) ≤
      ∑ z, (regionalPhysicalMatrix R (wireRecordProjectors bonds G z) A)ᴴ *
        regionalPhysicalMatrix R (wireRecordProjectors bonds G z) A := by
  classical
  intro s l r C w R A₀ hsmall hA
  let z₀ : Fin 3 → Fin d := fun _ ↦ 0
  have hcoh : regionalPhysicalMatrix R (fun _ ↦ 1) A₀ = 0 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [map_zero, LinearMap.zero_apply, ← norm_eq_zero]
    rw [g.referenceOpenNorm hp hd hL hx hy hw hh cut (fun _ ↦ 1) (fun _ _ ↦ rfl)]
    rw [trackMatrixProduct_one, Matrix.transpose_one]
    have he : Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm
        (1 : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) = 1 := Matrix.reindexLinearEquiv_one ℂ ℂ _
    rw [he, Matrix.mul_one, endpointMatrices_mul_zero, norm_zero, zero_mul]
  let K := normalizedWireRecords bonds G z₀
  have hK (e : Edge (torusGraph L L)) (he : ¬ ∃ i, e = g.cutBond (L := L) a b i (cut i)) : K e = 1 := by
    apply normalizedWireRecords_eq_one_of_off_cut
    rintro ⟨i,hi⟩
    exact he ⟨i,hi.symm.trans (hbonds i)⟩
  have hrecord :
      ∀ x, g.γ^2 * ‖x‖ ≤ ‖(regionalPhysicalMatrix R K A₀).toEuclideanLin x‖ := by
    intro x
    rw [g.referenceOpenNorm hp hd hL hx hy hw hh cut K hK]
    choose u v hu hv huv using normalizedWireRecords_outerProduct bonds G z₀
    have he : (fun i ↦ K (g.cutBond (L := L) a b i (cut i))) = fun i ↦ outerProduct (u i) (v i) :=
      funext fun i ↦ by rw [← hbonds i]; exact huv i
    rw [he]
    exact mul_le_mul_of_nonneg_right (g.gap u v hu hv) (norm_nonneg _)
  have hleft : ∀ j σ x y, ‖(nativeEndpointWord (p := p) (by omega) true true g.left j).2 σ x y‖ ≤ 1 :=
    fun j σ x y ↦ norm_reversePhysicalGateWord_entry _ (norm_endpointPhysicalGateWord_entry (by omega)
      true g.left g.leftUnitary) j σ x y
  have hright : ∀ j σ x y, ‖(nativeEndpointWord (p := p) (by omega) false false g.right j).2 σ x y‖ ≤ 1 :=
    norm_endpointPhysicalGateWord_entry (by omega) false g.right g.rightUnitary
  exact nativeGaugeReference_recordedGram_of_gap hL hp hx hy hh hw _ _ hleft hright A bonds
    (fun i ↦ ⟨_,hbonds i⟩) G z₀ u (g.γ^2) hu hu₁ (sq_nonneg _) hsmall hA hcoh hrecord

end PEPSProofs.GaugeGrouping
