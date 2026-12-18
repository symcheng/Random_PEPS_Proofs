import PEPSProofs.GaugeGroupingCoreReferenceEntries
import PEPSProofs.GaugeGroupingDigits

/-! Let a checked tile center store one physical symbol while applying its virtual gate. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The actual central vertex of the gate tile. -/
def nativeGateTileCenterSite (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool) :
    {v : TorusVertex L L // v ∈ gateTileTorusRegion hL a b} :=
  ⟨gateTileTorusSite hL a b (gateTileCenter upper),
    Finset.mem_map.mpr ⟨gateTileCenter upper, Finset.mem_univ _, rfl⟩⟩

/-- At the center, the physical index selects a matrix. Elsewhere the tile is the
same reference copy tensor with physical index zero. -/
noncomputable def nativePhysicalGateTileTensor {p d : ℕ} [NeZero p]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Fin p → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) : ℂ :=
  if v = (nativeGateTileCenterSite hL a b upper).val then
    nativeGateTileTensor hL a b upper (G σ) v x (0 : Fin p)
  else nativeGateTileTensor hL a b upper (G 0) v x σ

theorem norm_nativePhysicalGateTileTensor_of_entries {p d : ℕ} [NeZero p]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Fin p → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hG : ∀ σ i j, ‖G σ i j‖ ≤ 1)
    (v : TorusVertex L L) (x : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖nativePhysicalGateTileTensor hL a b upper G v x σ‖ ≤ 1 := by
  unfold nativePhysicalGateTileTensor
  split
  · exact norm_nativeGateTileTensor_of_entries hL a b upper _ (hG σ) v x 0
  · exact norm_nativeGateTileTensor_of_entries hL a b upper _ (hG 0) v x σ

open Classical in
/-- Fixing the physical configuration of the tile reads exactly the gate selected at
the center, and any nonzero physical spectator label makes the coefficient vanish. -/
theorem nativePhysicalGateTile_openRegion {p d : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (a b : ZMod L) (upper : Bool)
    (G : Fin p → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (gateTileTorusRegion hL a b) e} → Fin d)
    (σ : (v : {v : TorusVertex L L // v ∈ gateTileTorusRegion hL a b}) → Fin p) :
    graphOpenRegionNetwork (nativePhysicalGateTileTensor hL a b upper G)
      (gateTileTorusRegion hL a b) θ σ =
    if ∀ v, v ≠ nativeGateTileCenterSite hL a b upper → σ v = 0 then
      graphOpenRegionNetwork (nativeGateTileTensor (p := p) hL a b upper (G (σ (nativeGateTileCenterSite hL a b upper))))
        (gateTileTorusRegion hL a b) θ (fun _ ↦ 0)
    else 0 := by
  classical
  let R := gateTileTorusRegion hL a b
  let v₀ := nativeGateTileCenterSite hL a b upper
  by_cases hσ : ∀ v, v ≠ v₀ → σ v = 0
  · rw [ite_eq_left hσ]
    unfold graphOpenRegionNetwork
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    split
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      unfold nativePhysicalGateTileTensor
      by_cases hv : v.val = v₀.val
      · have he : v = v₀ := Subtype.ext hv
        subst v
        rw [ite_eq_left rfl]
      · rw [ite_eq_right hv, hσ v (fun hh ↦ hv (congrArg Subtype.val hh))]
        exact nativeGateTileTensor_eq_of_ne_center hL a b upper (G 0) (G (σ v₀)) v.val hv _ 0
    · rfl
  · rw [ite_eq_right hσ]
    push Not at hσ
    obtain ⟨v, hv, hvσ⟩ := hσ
    have hn : v.val ≠ v₀.val := fun he ↦ hv (Subtype.ext he)
    unfold graphOpenRegionNetwork
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ v)
      unfold nativePhysicalGateTileTensor
      rw [ite_eq_right hn]
      exact nativeGateTileTensor_zero_of_physical_ne hL a b upper (G 0) v.val _ (σ v) hvσ
    · rfl

/-- A two-wire entry that stores one digit on the low wire and carries its quotient.
The other active wire is copied. -/
def gateTileEmitDigit {p d : ℕ} (hp : 0 < p) (σ : Fin p) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun y x ↦ if y.1 = x.1 ∧ σ = (emitDigit hp x.2).1 ∧ y.2 = (emitDigit hp x.2).2 then 1 else 0

theorem norm_gateTileEmitDigit_entry {p d : ℕ} (hp : 0 < p) (σ : Fin p) (x y : Fin d × Fin d) :
    ‖gateTileEmitDigit hp σ y x‖ ≤ 1 := by
  unfold gateTileEmitDigit
  split <;> simp

end PEPSProofs.GaugeGrouping
