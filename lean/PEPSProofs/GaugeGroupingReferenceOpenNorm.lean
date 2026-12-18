import PEPSProofs.GaugeGroupingReferenceCircuit

/-! End-to-end norm identity for the actual reference PEPS with insertions on its three cuts. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {p d L : ℕ} [NeZero p] [NeZero d] [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) := {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

/-- The leftmost corridor column within the full reference rectangle. -/
def GaugeReferenceCircuit.corridorStart (g : GaugeReferenceCircuit p d) : ℕ :=
  2*Nat.clog p d + 6*endpointWordLength p d g.leftLen

/-- The actual horizontal bond of a chosen row and longitudinal cut coordinate. -/
def GaugeReferenceCircuit.cutBond {p d : ℕ} [NeZero d] (g : GaugeReferenceCircuit p d)
    (a b : ℕ) {B : ℕ} (i : Fin 3) (j : Fin B) : Edge (torusGraph L L) :=
  torusRightEdge ((a+g.corridorStart+j.val : ℕ),
    (b+2*Nat.clog p d+(gateTrackRow i).val : ℕ))

set_option maxHeartbeats 1700000 in
/-- The full reference map, in native boundary coordinates, has on every boundary
direction exactly the magnitude of the three-wire endpoint response. -/
theorem GaugeReferenceCircuit.referenceOpenNorm {a b B : ℕ} (g : GaugeReferenceCircuit p d)
    (hp : 2 ≤ p) (hd : 2 ≤ d) (hL : 8 ≤ L)
    (hx : a+g.width B ≤ L) (hy : b+g.height ≤ L) (hw : g.width B < L) (hh : g.height < L)
    (cut : Fin 3 → Fin B) (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, (¬ ∃ i, e = g.cutBond (L := L) a b i (cut i)) → K e = 1) :
    let R : Region (L := L) := torusContiguousRectangle a b (g.width B) g.height
    let A := g.referenceTensor hL hp hx hy
    let D := trackMatrixProduct (fun i ↦ K (g.cutBond (L := L) a b i (cut i)))
    ∀ x : EuclideanSpace ℂ (Boundary R → Fin d), ‖(regionalPhysicalMatrix R K A).toEuclideanLin x‖ =
      ‖leftEndpointMatrix g.U * Matrix.reindex (threeWireConfigEquiv d).symm
        (threeWireConfigEquiv d).symm Dᵀ * rightEndpointMatrix g.U‖ * ‖x‖ := by
  classical
  intro R A D
  let s := Nat.clog p d
  let l := endpointWordLength p d g.leftLen
  let r := endpointWordLength p d g.rightLen
  let w := g.width B
  let h := g.height
  let C : Region (L := L) := gaugeReferenceCore a b h w s
  let S : Region (L := L) := gaugeReferenceShell a b h w s
  have hs : 0 < s := Nat.clog_pos (by omega) (by omega)
  have hH : 4*s < h := by unfold h GaugeReferenceCircuit.height; omega
  have hW : 4*s < w := by unfold w GaugeReferenceCircuit.width nativeGaugeReferenceWidth; omega
  have hFull : S∪C = R := gaugeReferenceShell_union_core hH.le hW.le
  have hCore : C = torusContiguousRectangle (a+2*s) (b+2*s) (6*l+(B+1)+6*r) 7 := by
    unfold C gaugeReferenceCore
    congr 1
    · unfold w GaugeReferenceCircuit.width nativeGaugeReferenceWidth
      omega
    · unfold h GaugeReferenceCircuit.height
      omega
  have hShell (v : TorusVertex L L) (hv : v ∈ S) :
      A v = nativeReferenceShellTensor (by omega) s hx hy v :=
    nativeGaugeRectangleReference_eq_shell hL (by omega) s hx hy _ _ v hv
  have hfit : a+2*s+6*l+(B+1) ≤ L := by
    unfold GaugeReferenceCircuit.width nativeGaugeReferenceWidth at hx
    dsimp only [l,s]
    omega
  have hfit' : b+2*s+7 ≤ L := by unfold GaugeReferenceCircuit.height at hy; dsimp only [s]; omega
  have hBond (i : Fin 3) :
      (nativeCorridorInternalBond hfit hfit' i (cut i)).val = g.cutBond (L := L) a b i (cut i) := by
    unfold GaugeReferenceCircuit.cutBond GaugeReferenceCircuit.corridorStart
    change torusRightEdge (((a+2*s+6*l+(cut i).val : ℕ) : ZMod L),
      ((b+2*s+(gateTrackRow i).val : ℕ) : ZMod L)) = _
    rw [add_assoc a (2*s) (6*l)]
  have hcut (i : Fin 3) :
      (g.cutBond (L := L) a b i (cut i)).val.1 ∈ C ∧
        (g.cutBond (L := L) a b i (cut i)).val.2 ∈ C := by
    let e := nativeCorridorInternalBond hfit hfit' i (cut i)
    rw [← hBond i,hCore]
    change e.val.val.1 ∈ torusContiguousRectangle (a+2*s) (b+2*s) (6*l+(B+1)+6*r) 7 ∧
      e.val.val.2 ∈ torusContiguousRectangle (a+2*s) (b+2*s) (6*l+(B+1)+6*r) 7
    have hleft := e.property.1
    have hright := e.property.2
    simp only [mem_torusContiguousRectangle] at hleft hright ⊢
    constructor <;> omega
  have hKinside (e : Edge (torusGraph L L)) (he : ¬ (e.val.1 ∈ C ∧ e.val.2 ∈ C)) : K e = 1 := by
    apply hK
    rintro ⟨i,rfl⟩
    exact he (hcut i)
  have hKN (e : Edge (torusGraph L L)) (he : ¬ ∃ i, e = (nativeCorridorInternalBond hfit hfit' i (cut i)).val) :
      K e = 1 := hK e (fun ⟨i,hi⟩ ↦ he ⟨i,hi.trans (hBond i).symm⟩)
  have hn := nativeGaugeReferenceCore_norm hL hp hd g.U g.left g.right g.leftCompile g.rightCompile K cut hx hy hKN
  have hD : trackMatrixProduct (K ∘ fun i ↦ (nativeCorridorInternalBond hfit hfit' i (cut i)).val) = D := by
    apply congrArg trackMatrixProduct
    exact funext fun i ↦ congrArg K (hBond i)
  have hcoreNorm : ‖(WithLp.toLp 2 (fun σ : Sites C → Fin p ↦
      graphOpenInsertedRegion C (fun e ↦ K e.val) A (fun _ ↦ 0) σ) : EuclideanSpace ℂ (Sites C → Fin p))‖ =
      ‖leftEndpointMatrix g.U * Matrix.reindex (threeWireConfigEquiv d).symm
        (threeWireConfigEquiv d).symm Dᵀ * rightEndpointMatrix g.U‖ := by
    rw [hCore, ← hD]
    exact hn
  rw [← hFull]
  intro x
  have hr := norm_regionalPhysicalMatrix_shell_apply hp hx hy hh hw hH hW hs A hShell K hKinside x
  exact hr.trans (congrArg (· * ‖x‖) hcoreNorm)

end PEPSProofs.GaugeGrouping
