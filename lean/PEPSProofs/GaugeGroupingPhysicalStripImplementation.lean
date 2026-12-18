import PEPSProofs.GaugeGroupingCoreTrackProduct
import PEPSProofs.GaugeGroupingPhysicalGateSites
import PEPSProofs.GaugeGroupingEndpointWords

/-! The filtered and digit-emitting gate word on an actual native endpoint strip. -/

open TNLean.PEPS ManyBody
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Sites (R : Region (L := L)) := {v : TorusVertex L L // v ∈ R}

open Classical in
/-- The track matrix selected by a native physical configuration of a gate strip.
A spectator outside its physical zero row eliminates the whole coefficient. -/
noncomputable def nativePhysicalStripEffective {p d k : ℕ} [NeZero p]
    (hL : 8 ≤ L) {a b : ℕ} (hx : a + 6 * k < L) (hy : b + 7 ≤ L)
    (g : Fin k → PhysicalGateTileInstruction p d)
    (σ : Sites (L := L) (torusContiguousRectangle a b (6*k) 7) → Fin p) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  if ∀ v, (∀ j, v ≠ nativePhysicalGateStripCenter hL hx hy g j) → σ v = 0 then
    gateStripProduct k (selectedPhysicalGates g (σ ∘ nativePhysicalGateStripCenter hL hx hy g))
  else 0

/-- A native gate strip with identity internal bonds realizes its physical track matrix. -/
theorem insertedTrackImplementation_nativePhysicalStrip {p d k : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) {a b : ℕ} (ha : 0 < a) (hx : a + 6 * (k+1) < L) (hy : b + 7 ≤ L)
    (g : Fin (k+1) → PhysicalGateTileInstruction p d)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (σ : Sites (L := L) (torusContiguousRectangle a b (6*(k+1)) 7) → Fin p)
    (hA : ∀ v ∈ torusContiguousRectangle a b (6*(k+1)) 7, A v = nativePhysicalGateStripTensor hL a b g v)
    (hK : ∀ e : Edge (torusGraph L L), e.1.1 ∈ torusContiguousRectangle a b (6*(k+1)) 7 →
      e.1.2 ∈ torusContiguousRectangle a b (6*(k+1)) 7 → K e = 1) :
    InsertedTrackImplementation ha (show 0 < 6*(k+1) by omega) hx hy K A σ
      (nativePhysicalStripEffective hL hx hy g σ) := by
  classical
  intro θ hθ
  let R : Region (L := L) := torusContiguousRectangle a b (6*(k+1)) 7
  have hK' : (fun e : {e : Edge (torusGraph L L) // e.1.1 ∈ R ∧ e.1.2 ∈ R} ↦ K e.val) =
      (fun _ ↦ 1) := funext fun e ↦ hK e.val e.property.1 e.property.2
  rw [hK', graphOpenInsertedRegion_one, graphOpenRegionNetwork_congr_site R θ σ hA]
  unfold nativePhysicalStripEffective
  by_cases hs : ∀ v, (∀ j, v ≠ nativePhysicalGateStripCenter hL hx hy g j) → σ v = 0
  · rw [ite_eq_left hs]
    have hv j (v : Sites R) (hm : v.val ∈ torusContiguousRectangle (a + 6*j.val) b 6 7)
        (hne : v.val ≠ (nativePhysicalGateStripCenter hL hx hy g j).val) : σ v = 0 := by
      apply hs
      intro i he
      have hj : i = j := by
        have hcell := nativePhysicalGateStripCenter_mem_cell hL hx hy g i
        rw [he] at hm
        rw [mem_torusContiguousRectangle] at hcell hm
        exact Fin.ext (by omega)
      exact hne (congrArg Subtype.val (he.trans (congrArg (nativePhysicalGateStripCenter hL hx hy g) hj)))
    exact nativePhysicalGateStrip_openRegion hL ha hx hy g R rfl θ hθ σ hv
  · rw [ite_eq_right hs]
    push Not at hs
    obtain ⟨v,hv,hσ⟩ := hs
    exact nativePhysicalGateStrip_openRegion_spectator_zero hL hx hy g θ σ v hv hσ

end PEPSProofs.GaugeGrouping
