import PEPSProofs.GaugeGroupingBoundaryShellGeometry
import PEPSProofs.GaugeGroupingCorridor

/-! Reference copy tensors along three straight native identity wires. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

/-- On a track, the horizontal virtual coordinate is copied. Off the tracks all ports
are fixed to zero. The reference corridor has physical index zero at every site. -/
noncomputable def corridorReferenceSiteTensor {p d w : ℕ} [NeZero p] [NeZero d]
    (z : Fin w × Fin 7) (x : Fin 4 → Fin d) (σ : Fin p) : ℂ := by
  classical
  exact if σ = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧
    (if z.2 ∈ Set.range gateTrackRow then x 1 = x 3 else x 1 = 0 ∧ x 3 = 0)
  then 1 else 0

theorem norm_corridorReferenceSiteTensor_le_one {p d w : ℕ} [NeZero p] [NeZero d]
    (z : Fin w × Fin 7) (x : Fin 4 → Fin d) (σ : Fin p) :
    ‖corridorReferenceSiteTensor z x σ‖ ≤ 1 := by
  classical
  by_cases h : σ = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧
    (if z.2 ∈ Set.range gateTrackRow then x 1 = x 3 else x 1 = 0 ∧ x 3 = 0)
  · simp only [corridorReferenceSiteTensor, ite_eq_left h, norm_one, le_refl]
  · simp only [corridorReferenceSiteTensor, ite_eq_right h, norm_zero, zero_le_one]

/-- Nonzero entries are exactly the physical-zero copy and unused-port constraints. -/
theorem corridorReferenceSiteTensor_ne_zero_iff {p d w : ℕ} [NeZero p] [NeZero d]
    (z : Fin w × Fin 7) (x : Fin 4 → Fin d) (σ : Fin p) :
    corridorReferenceSiteTensor z x σ ≠ 0 ↔ σ = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧
      (if z.2 ∈ Set.range gateTrackRow then x 1 = x 3 else x 1 = 0 ∧ x 3 = 0) := by
  classical
  unfold corridorReferenceSiteTensor
  by_cases h : σ = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧
    (if z.2 ∈ Set.range gateTrackRow then x 1 = x 3 else x 1 = 0 ∧ x 3 = 0)
  · simp [h]
  · constructor
    · intro hne
      exact (hne (ite_eq_right h)).elim
    · intro ht
      exact (h ht).elim

/-- A labelled rail at one of the three rows includes its two open virtual edges. -/
def corridorGridRail {w : ℕ} (i : Fin 3) (x : Fin (w + 1)) : RectangleWireGridEdge 7 w :=
  .inl (x, gateTrackRow i)

theorem corridorGridRail_injective {w : ℕ} :
    Function.Injective (fun z : Fin 3 × Fin (w + 1) ↦ corridorGridRail z.1 z.2) := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl.inj h)
  exact Prod.ext (gateTrackRow.injective h₂) h₁

theorem corridorGridRail_input {w : ℕ} (i : Fin 3) (x : Fin w) :
    rectangleWireGridPort (x, gateTrackRow i) 3 = corridorGridRail i x.castSucc := rfl

theorem corridorGridRail_output {w : ℕ} (i : Fin 3) (x : Fin w) :
    rectangleWireGridPort (x, gateTrackRow i) 1 = corridorGridRail i x.succ := rfl

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The actual horizontal corridor bond at a grid rail coordinate. -/
noncomputable def nativeCorridorRail {w : ℕ}
    (h₇ : 7 < L) (hw : w < L) (a b : ZMod L) :
    Fin 3 × Fin (w + 1) ↪ Edge (torusGraph L L) :=
  (⟨fun z ↦ corridorGridRail z.1 z.2, corridorGridRail_injective⟩ :
    Fin 3 × Fin (w + 1) ↪ RectangleWireGridEdge 7 w).trans
    (rectangleWireGridEdge h₇ hw a b)

/-- The interior rail bond immediately after a given column is the same native edge
selected by the crossing-bond existence lemma. -/
theorem nativeCorridorRail_succ {w : ℕ}
    (h₇ : 7 < L) (hw : w < L) (a b : ℕ) (i : Fin 3) (j : Fin w) :
    nativeCorridorRail h₇ hw (a : ZMod L) (b : ZMod L) (i, j.succ) =
      torusRightEdge ((a + j.val : ℕ), (b + (gateTrackRow i).val : ℕ)) := by
  change torusRightEdge ((a : ZMod L) + ((j.val + 1 : ℕ) : ZMod L) - 1,
    (b : ZMod L) + ((gateTrackRow i).val : ZMod L)) = _
  rw [Nat.cast_add _ 1, Nat.cast_one, ← add_assoc, add_sub_cancel_right, Nat.cast_add, Nat.cast_add]

/-- Implement the identity corridor in the same native coordinate chart as the gate strips. -/
noncomputable def nativeCorridorTensor {a b w p d : ℕ} [NeZero p] [NeZero d]
    (hx : a + w ≤ L) (hy : b + 7 ≤ L)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) : ℂ :=
  if hv : v ∈ torusContiguousRectangle a b w 7 then
    corridorReferenceSiteTensor ((rectangleWireGridSiteEquiv hx hy).symm ⟨v, hv⟩)
      (fun i ↦ x (torusIncidentLeg v i)) σ else 0

/-- The transport is literal on all physical and virtual labels of a corridor site. -/
theorem nativeCorridorTensor_chart {a b w p d : ℕ} [NeZero p] [NeZero d]
    (hx : a + w ≤ L) (hy : b + 7 ≤ L) (z : Fin w × Fin 7)
    (x : IncidentEdge (torusGraph L L) ((rectangleWireGridSiteEquiv hx hy) z).val → Fin d) (σ : Fin p) :
    nativeCorridorTensor hx hy ((rectangleWireGridSiteEquiv hx hy) z).val x σ =
      corridorReferenceSiteTensor z (fun i ↦ x (torusIncidentLeg ((rectangleWireGridSiteEquiv hx hy) z).val i)) σ := by
  unfold nativeCorridorTensor
  rw [dite_eq_left ((rectangleWireGridSiteEquiv hx hy) z).property]
  rw [show (⟨((rectangleWireGridSiteEquiv hx hy) z).val, _⟩ :
      {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w 7}) =
      (rectangleWireGridSiteEquiv hx hy) z from rfl, Equiv.symm_apply_apply]

theorem norm_nativeCorridorTensor_le_one {a b w p d : ℕ} [NeZero p] [NeZero d]
    (hx : a + w ≤ L) (hy : b + 7 ≤ L)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖nativeCorridorTensor hx hy v x σ‖ ≤ 1 := by
  unfold nativeCorridorTensor
  split
  · exact norm_corridorReferenceSiteTensor_le_one _ _ _
  · simp

end PEPSProofs.GaugeGrouping
