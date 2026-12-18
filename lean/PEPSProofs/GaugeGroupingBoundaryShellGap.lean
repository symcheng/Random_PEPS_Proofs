import PEPSProofs.GaugeGroupingBoundaryShellMatrix

/-! The actual open matrix has the core singular value on every boundary direction. -/

open TNLean.PEPS ManyBody Matrix
open scoped Matrix InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

/-- The norm of the native boundary response is the core output norm times the input norm. -/
theorem norm_regionalPhysicalMatrix_shell_apply {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a+w ≤ L) (hy : b+h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (hA : ∀ v ∈ gaugeReferenceShell a b h w (Nat.clog p d),
      A v = nativeReferenceShellTensor (by omega) (Nat.clog p d) hx hy v)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, ¬ (e.val.1 ∈ gaugeReferenceCore a b h w (Nat.clog p d) ∧
                  e.val.2 ∈ gaugeReferenceCore a b h w (Nat.clog p d)) → K e = 1) :
    let S := gaugeReferenceShell (L := L) a b h w (Nat.clog p d)
    let C := gaugeReferenceCore (L := L) a b h w (Nat.clog p d)
    let ξ : EuclideanSpace ℂ (Sites C → Fin p) := WithLp.toLp 2 (fun σ ↦
      graphOpenInsertedRegion C (fun e ↦ K e.val) A (fun _ ↦ 0) σ)
    ∀ x : EuclideanSpace ℂ (Boundary (S ∪ C) → Fin d),
      ‖(regionalPhysicalMatrix (S ∪ C) K A).toEuclideanLin x‖ = ‖ξ‖ * ‖x‖ := by
  classical
  intro S C ξ x
  let R := gaugeReferencePhysicalSplit (L := L) (a := a) (b := b) (h := h) (w := w)
      (s := Nat.clog p d) (p := p)
  let E := Matrix.basisInclusion (nativeBoundaryShellExteriorEmbedding hp hx hy hfit wfit hh hw hs)
  let B := regionalPhysicalMatrix (S ∪ C) K A
  have hR : Matrix.reindex R (Equiv.refl _) B = boundaryRecordMap E ξ :=
    regionalPhysicalMatrix_shell_factorization hp hx hy hfit wfit hh hw hs A hA K hK
  have hcoord :
      (Matrix.reindex R (Equiv.refl _) B) *ᵥ x.ofLp = fun j ↦ (B *ᵥ x.ofLp) (R.symm j) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply]
  have hval :
      ‖(WithLp.toLp 2 ((Matrix.reindex R (Equiv.refl _) B) *ᵥ x.ofLp) :
        EuclideanSpace ℂ ((Sites S → Fin p) × (Sites C → Fin p)))‖ = ‖B.toEuclideanLin x‖ := by
    rw [hcoord]
    change ‖LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ R (B.toEuclideanLin x)‖ = _
    exact LinearIsometryEquiv.norm_map _ _
  rw [hR, norm_boundaryRecordMap_mulVec _ (Matrix.basisInclusion_isIsometry _)] at hval
  exact hval.symm

end PEPSProofs.GaugeGrouping
