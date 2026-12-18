import PEPSProofs.GaugeGroupingPhysicalStripImplementation
import PEPSProofs.GaugeGroupingBoundaryShellMatrix

/-! One actual native reference tensor for every site of the packed rectangle. -/

open TNLean.PEPS ManyBody
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

/-- Two fixed gate words and side strips add constant width to the crossing corridor. -/
def nativeGaugeReferenceWidth (s left corridor right : ℕ) : ℕ :=
  4*s + (6*left + (corridor+1)) + 6*right

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The two physical gate words, identity corridor, and boundary encoders in the
same native vertex and incident-bond coordinates as the Gaussian tensors. -/
noncomputable def nativeGaugeRectangleReference {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (v : TorusVertex L L) :
    (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ := by
  classical
  have hx' : a + (nativeGaugeReferenceWidth s l c r) ≤ L := hx
  have hc : (a+2*s+6*l)+(c+1) ≤ L := by unfold nativeGaugeReferenceWidth at hx'; omega
  exact if v ∈ gaugeReferenceShell a b (4*s+7) (nativeGaugeReferenceWidth s l c r) s then
    nativeReferenceShellTensor hp s hx hy v
  else if v ∈ torusContiguousRectangle (a+2*s) (b+2*s) (6*l) 7 then
    nativePhysicalGateStripTensor hL (a+2*s) (b+2*s) left v
  else if v ∈ torusContiguousRectangle (a+2*s+6*l) (b+2*s) (c+1) 7 then
    nativeCorridorTensor hc (show b+2*s+7 ≤ L by omega) v
  else nativePhysicalGateStripTensor hL (a+2*s+(6*l+(c+1))) (b+2*s) right v

theorem nativeGaugeRectangleReference_eq_shell {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (v : TorusVertex L L)
    (hv : v ∈ gaugeReferenceShell a b (4*s+7) (nativeGaugeReferenceWidth s l c r) s) :
    nativeGaugeRectangleReference hL hp s hx hy left right v = nativeReferenceShellTensor hp s hx hy v := by
  unfold nativeGaugeRectangleReference
  rw [ite_eq_left hv]

omit [Fact (1 < L)] [Fact (2 < L)] in
private theorem not_mem_shell_of_columns {a b l c r s x n : ℕ}
    (h₁ : a+2*s ≤ x) (h₂ : x+n ≤ a+2*s+6*l+(c+1)+6*r)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle x (b+2*s) n 7) :
    v ∉ gaugeReferenceShell a b (4*s+7) (nativeGaugeReferenceWidth s l c r) s := by
  intro hg
  apply (Finset.mem_sdiff.mp hg).2
  unfold gaugeReferenceCore
  rw [mem_torusContiguousRectangle] at hv ⊢
  unfold nativeGaugeReferenceWidth
  omega

theorem nativeGaugeRectangleReference_eq_left {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle (a+2*s) (b+2*s) (6*l) 7) :
    nativeGaugeRectangleReference hL hp s hx hy left right v = nativePhysicalGateStripTensor hL (a+2*s) (b+2*s) left v := by
  unfold nativeGaugeRectangleReference
  rw [ite_eq_right (not_mem_shell_of_columns (by omega) (by omega) v hv), ite_eq_left hv]

theorem nativeGaugeRectangleReference_eq_corridor {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle (a+2*s+6*l) (b+2*s) (c+1) 7) :
    nativeGaugeRectangleReference hL hp s hx hy left right v =
      nativeCorridorTensor (show a+2*s+6*l+(c+1) ≤ L by unfold nativeGaugeReferenceWidth at hx; omega)
        (show b+2*s+7 ≤ L by omega) v := by
  have hleft : v ∉ torusContiguousRectangle (a+2*s) (b+2*s) (6*l) 7 := by
    intro h
    rw [mem_torusContiguousRectangle] at h hv
    omega
  unfold nativeGaugeRectangleReference
  rw [ite_eq_right (not_mem_shell_of_columns (by omega) (by omega) v hv),
    ite_eq_right hleft, ite_eq_left hv]

theorem nativeGaugeRectangleReference_eq_right {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle (a+2*s+(6*l+(c+1))) (b+2*s) (6*r) 7) :
    nativeGaugeRectangleReference hL hp s hx hy left right v =
      nativePhysicalGateStripTensor hL (a+2*s+(6*l+(c+1))) (b+2*s) right v := by
  have hleft : v ∉ torusContiguousRectangle (a+2*s) (b+2*s) (6*l) 7 := by
    intro h
    rw [mem_torusContiguousRectangle] at h hv
    omega
  have hc : v ∉ torusContiguousRectangle (a+2*s+6*l) (b+2*s) (c+1) 7 := by
    intro h
    rw [mem_torusContiguousRectangle] at h hv
    omega
  unfold nativeGaugeRectangleReference
  rw [ite_eq_right (not_mem_shell_of_columns (by omega) (by omega) v hv),
    ite_eq_right hleft, ite_eq_right hc]

/-- Entrywise bound for the reference tensor on the actual torus. -/
theorem norm_nativeGaugeRectangleReference_le_one {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 0 < p) (s : ℕ)
    (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (hl : ∀ j σ i t, ‖(left j).2 σ i t‖ ≤ 1) (hr : ∀ j σ i t, ‖(right j).2 σ i t‖ ≤ 1)
    (v : TorusVertex L L) (q : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖nativeGaugeRectangleReference hL hp s hx hy left right v q σ‖ ≤ 1 := by
  unfold nativeGaugeRectangleReference
  split
  · unfold nativeReferenceShellTensor
    split
    · exact norm_nativeBoundaryReferenceSiteTensor_le_one _ _ _ _ _ _
    · simp
  · split
    · exact norm_nativePhysicalGateStripTensor_of_entries _ _ _ _ hl _ _ _
    · split
      · exact norm_nativeCorridorTensor_le_one _ _ _ _ _
      · exact norm_nativePhysicalGateStripTensor_of_entries _ _ _ _ hr _ _ _

end PEPSProofs.GaugeGrouping
