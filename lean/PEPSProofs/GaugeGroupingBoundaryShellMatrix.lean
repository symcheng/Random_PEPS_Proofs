import PEPSProofs.GaugeGroupingBoundaryShellGluing

/-! The native shell factor is an actual isometry tensored with the core coefficient vector. -/

open TNLean.PEPS ManyBody Matrix
open scoped Matrix InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

/-- The outer boundary labels embed into the shell physical configurations. -/
noncomputable def nativeBoundaryShellExteriorEmbedding {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d) :
    (Boundary (gaugeReferenceShell (L := L) a b h w (Nat.clog p d) ∪
      gaugeReferenceCore a b h w (Nat.clog p d)) → Fin d) ↪
      (Sites (gaugeReferenceShell (L := L) a b h w (Nat.clog p d)) → Fin p) :=
  (nativeBoundaryShellExteriorLabels hx hy hfit wfit hh hw hs).trans
    (boundaryDigitsSiteEmbedding hp (nativeBoundaryShellEmissionSites hx hy hh hw))

/-- Keep the physical output coordinates for the shell and core separately. -/
def gaugeReferencePhysicalSplit {a b h w s p : ℕ} :
    (Sites (gaugeReferenceShell (L := L) a b h w s ∪ gaugeReferenceCore a b h w s) → Fin p) ≃
      (Sites (gaugeReferenceShell (L := L) a b h w s) → Fin p) ×
        (Sites (gaugeReferenceCore (L := L) a b h w s) → Fin p) :=
  (Equiv.piFinsetUnion (fun _ : TorusVertex L L ↦ Fin p)
    (gaugeReferenceShell_disjoint_core (L := L) a b h w s)).symm

set_option maxHeartbeats 1200000 in
/-- The physical matrix of the full reference rectangle is exactly the shell isometry
tensored with the core vector, after reindexing the output coordinates. -/
theorem regionalPhysicalMatrix_shell_factorization {a b h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (hh : 4 * Nat.clog p d < h) (hw : 4 * Nat.clog p d < w) (hs : 0 < Nat.clog p d)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (hA : ∀ v ∈ gaugeReferenceShell a b h w (Nat.clog p d),
      A v = nativeReferenceShellTensor (by omega) (Nat.clog p d) hx hy v)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ e, ¬ (e.val.1 ∈ gaugeReferenceCore a b h w (Nat.clog p d) ∧
                  e.val.2 ∈ gaugeReferenceCore a b h w (Nat.clog p d)) → K e = 1) :
    let S := gaugeReferenceShell (L := L) a b h w (Nat.clog p d)
    let C := gaugeReferenceCore (L := L) a b h w (Nat.clog p d)
    let R := gaugeReferencePhysicalSplit (L := L) (a := a) (b := b) (h := h) (w := w)
      (s := Nat.clog p d) (p := p)
    let E := Matrix.basisInclusion (nativeBoundaryShellExteriorEmbedding hp hx hy hfit wfit hh hw hs)
    let ξ := WithLp.toLp 2 (fun σ : Sites C → Fin p ↦
      graphOpenInsertedRegion C (fun e ↦ K e.val) A (fun _ ↦ 0) σ)
    Matrix.reindex R (Equiv.refl _) (regionalPhysicalMatrix (S ∪ C) K A) = boundaryRecordMap E ξ := by
  classical
  let S : Region (L := L) := gaugeReferenceShell a b h w (Nat.clog p d)
  let C : Region (L := L) := gaugeReferenceCore a b h w (Nat.clog p d)
  let hd := gaugeReferenceShell_disjoint_core (L := L) a b h w (Nat.clog p d)
  let F := Equiv.piFinsetUnion (fun _ : TorusVertex L L ↦ Fin p) hd
  dsimp only
  ext ⟨σS,σC⟩ θ
  let σ := F (σS, σC)
  have hS : (fun v : Sites S ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) = σS :=
    funext fun v ↦ Equiv.piFinsetUnion_left (fun _ ↦ Fin p) hd v.property _
  have hC : (fun v : Sites C ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) = σC :=
    funext fun v ↦ Equiv.piFinsetUnion_right (fun _ ↦ Fin p) hd v.property _
  have hc := graphOpenInsertedRegion_shell_separate hp hx hy hfit wfit hh hw hs A hA
    (fun e ↦ K e.val) (fun e ↦ hK e.val) θ σ
  dsimp only at hc
  rw [hS, hC] at hc
  change graphOpenInsertedRegion (S ∪ C) (fun e ↦ K e.val) A θ σ = _
  rw [hc]
  unfold boundaryRecordMap Matrix.basisInclusion
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  change _ = (if σS = nativeBoundaryShellExpectedPhysical hp hx hy hh hw
      (nativeBoundaryShellExteriorLabels hx hy hfit wfit hh hw hs θ) then 1 else 0) * _
  by_cases he : σS = nativeBoundaryShellExpectedPhysical hp hx hy hh hw
      (nativeBoundaryShellExteriorLabels hx hy hfit wfit hh hw hs θ)
  · rw [ite_eq_left he, one_mul]
    unfold nativeBoundaryShellExteriorLabels at he
    exact ite_eq_left he
  · rw [ite_eq_right he, zero_mul]
    unfold nativeBoundaryShellExteriorLabels at he
    exact ite_eq_right he

end PEPSProofs.GaugeGrouping
