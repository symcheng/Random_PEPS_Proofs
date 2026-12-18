import PEPSProofs.GaugeGroupingNativeReferenceCoreNorm
import PEPSProofs.GaugeGroupingBoundaryShellGap
import PEPSProofs.GaugeGroupingReferenceRectangleGram
import PEPSProofs.GaugeGroupingEndpointEntryBounds

/-! Choose the finite reference circuit and a uniform radius before choosing a lattice or cuts. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

/-- Fixed unitary words and the uniform gap of the separator in the paper's product coordinates. -/
structure GaugeReferenceCircuit (p d : ℕ) [NeZero d] where
  U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d
  leftLen : ℕ
  rightLen : ℕ
  left : Fin leftLen → GateTileInstruction d
  right : Fin rightLen → GateTileInstruction d
  leftUnitary : ∀ j, (left j).2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ
  rightUnitary : ∀ j, (right j).2 ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ
  leftCompile : gateStripProduct leftLen left = Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
    (separatorUnitaryMatrix U)
  rightCompile : gateStripProduct rightLen right = Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d)
    ((separatorUnitaryMatrix U).map star)
  γ : ℝ
  γpos : 0 < γ
  gap : ∀ u v : Fin 3 → EuclideanSpace ℂ (Fin d), (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) →
    γ^2 ≤ ‖leftEndpointMatrix U *
      Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm
        (trackMatrixProduct (fun i ↦ outerProduct (u i) (v i)))ᵀ * rightEndpointMatrix U‖

/-- These words, their sizes, and their positive separator gap are independent of
the ambient torus, its input tensors, the grouping, and all gauges. -/
theorem exists_gaugeReferenceCircuit (p d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    Nonempty (GaugeReferenceCircuit p d) := by
  obtain ⟨U,γ,hγ,hgap⟩ := exists_trackRankOneEndpointGap hd
  obtain ⟨l,r,g,q,hg,hq,hg',hq'⟩ := exists_separatorEndpointWords U
  exact ⟨⟨U,l+1,r+1,g,q,hg,hq,hg',hq',γ,hγ,hgap⟩⟩

variable {p d : ℕ} [NeZero p] [NeZero d]

/-- Total height, including the two respective inward digit strips. -/
def GaugeReferenceCircuit.height (_ : GaugeReferenceCircuit p d) : ℕ := 4*Nat.clog p d+7

/-- Total width, including the corridor of (B+1) sites and the fixed circuits. -/
def GaugeReferenceCircuit.width (g : GaugeReferenceCircuit p d) (B : ℕ) : ℕ :=
  nativeGaugeReferenceWidth (Nat.clog p d) (endpointWordLength p d g.leftLen) B (endpointWordLength p d g.rightLen)

/-- Its actual positioned rectangle reference tensor. -/
noncomputable def GaugeReferenceCircuit.referenceTensor {L a b B : ℕ}
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (g : GaugeReferenceCircuit p d)
    (hL : 8 ≤ L) (hp : 2 ≤ p) (hx : a+g.width B ≤ L) (hy : b+g.height ≤ L)
    (v : TorusVertex L L) : (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ :=
  nativeGaugeRectangleReference hL (by omega) (Nat.clog p d) hx hy
    (nativeEndpointWord (by omega) true true g.left) (nativeEndpointWord (by omega) false false g.right) v

omit [NeZero p] in
/-- A positive shared radius works at every width for this fixed circuit. -/
theorem GaugeReferenceCircuit.exists_radius (g : GaugeReferenceCircuit p d) :
    let s := Nat.clog p d
    let l := endpointWordLength p d g.leftLen
    let r := endpointWordLength p d g.rightLen
    let C := gaugeColumnPerturbationConstant p d (4*s+6)
    ∃ ρ > (0 : ℝ), ∀ w : ℕ, 0 < w → ρ/w ≤ 1 ∧
      Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) *
        (w*(C*(ρ/w))*(2*C)^(4*s+6*l+6*r)*(1+C*(ρ/w))^w) ≤ g.γ^2/4 := by
  intro s l r C
  exact exists_nativeGaugeReferenceRadius p d l r (g.γ^2) (Nat.pos_of_ne_zero (NeZero.ne d))
    (sq_pos_of_pos g.γpos)

end PEPSProofs.GaugeGrouping
