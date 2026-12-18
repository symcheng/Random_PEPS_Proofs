import PEPSProofs.GaugeGroupingPhysicalGateTile

/-! Use the checked gate strip after fixing the physical output at each gate center. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

abbrev PhysicalGateTileInstruction (p d : ℕ) :=
  Bool × (Fin p → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The checked physical gate tiles occupy consecutive six-column cells of the native strip. -/
noncomputable def nativePhysicalGateStripTensor {p d : ℕ} [NeZero p] (hL : 8 ≤ L) (a b : ℕ) {k : ℕ}
    (g : Fin k → PhysicalGateTileInstruction p d) (v : TorusVertex L L) :
    (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ :=
  let j := (v.1.val - a) / 6
  if h : j < k then
    nativePhysicalGateTileTensor hL ((a + 6 * j : ℕ) : ZMod L) (b : ZMod L)
      (g ⟨j, h⟩).1 (g ⟨j, h⟩).2 v
  else 0

theorem nativePhysicalGateStripTensor_eq_tile {p d : ℕ} [NeZero p] (hL : 8 ≤ L)
    (a b : ℕ) {k : ℕ} (g : Fin k → PhysicalGateTileInstruction p d) (j : Fin k)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7) :
    nativePhysicalGateStripTensor hL a b g v =
      nativePhysicalGateTileTensor hL ((a + 6 * j.val : ℕ) : ZMod L) (b : ZMod L)
        (g j).1 (g j).2 v := by
  rw [mem_torusContiguousRectangle] at hv
  have hj : (v.1.val - a) / 6 = j.val := by omega
  simp only [nativePhysicalGateStripTensor, hj, dite_eq_left j.isLt]

/-- The center of each physical gate is an actual site of the whole strip. -/
def nativePhysicalGateStripCenter {p d k : ℕ} (hL : 8 ≤ L) {a b : ℕ}
    (hx : a + 6 * k < L) (hy : b + 7 ≤ L) (g : Fin k → PhysicalGateTileInstruction p d) (j : Fin k) :
    {v : TorusVertex L L // v ∈ torusContiguousRectangle a b (6 * k) 7} := by
  let v := nativeGateTileCenterSite hL ((a + 6 * j.val : ℕ) : ZMod L) (b : ZMod L) (g j).1
  refine ⟨v.val, ?_⟩
  have hj := j.isLt
  have he := gateTileTorusRegion_eq_rectangle hL (show a + 6 * j.val + 6 ≤ L by omega) hy
  have hv : v.val ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7 :=
    (congrArg (fun R : Finset (TorusVertex L L) ↦ v.val ∈ R) he).mp v.property
  rw [mem_torusContiguousRectangle] at hv ⊢
  omega

omit [Fact (2 < L)] in
private theorem graphOpenRegionNetwork_congr_physical {p d : ℕ}
    {A B : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ}
    (R : Finset (TorusVertex L L))
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e} → Fin d)
    (σ σ' : {v : TorusVertex L L // v ∈ R} → Fin p)
    (h : ∀ v x, A v.val x (σ v) = B v.val x (σ' v)) :
    graphOpenRegionNetwork A R θ σ = graphOpenRegionNetwork B R θ σ' := by
  unfold graphOpenRegionNetwork
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  split
  · exact Finset.prod_congr rfl fun v _ ↦ h v _
  · rfl

/-- The physical gate strip evaluates to the exact product of the gates selected by
the physical outputs of its centers. Every noncenter output lies in physical row zero. -/
theorem nativePhysicalGateStrip_openRegion {p d k : ℕ} [NeZero p] [NeZero d] (hL : 8 ≤ L)
    {a b : ℕ} (ha : 0 < a) (hx : a + 6 * (k + 1) < L) (hy : b + 7 ≤ L)
    (g : Fin (k + 1) → PhysicalGateTileInstruction p d)
    (R := (torusContiguousRectangle a b (6 * (k + 1)) 7 : Finset (TorusVertex L L)))
    (hR : R = torusContiguousRectangle a b (6 * (k + 1)) 7)
    (θ : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e} → Fin d) (hθ : gaugeStripSupported a b (6 * (k + 1)) θ)
    (σ : {v : TorusVertex L L // v ∈ R} → Fin p)
    (hσ : ∀ j (v : {v : TorusVertex L L // v ∈ R}),
      v.val ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7 →
      v.val ≠ (nativePhysicalGateStripCenter hL hx hy g j).val → σ v = 0) :
    let effective (j : Fin (k + 1)) :=
      ((g j).1, (g j).2 (σ ⟨(nativePhysicalGateStripCenter hL hx hy g j).val,
        by rw [hR]; exact (nativePhysicalGateStripCenter hL hx hy g j).property⟩))
    graphOpenRegionNetwork (nativePhysicalGateStripTensor hL a b g) R θ σ =
      gateStripProduct (k + 1) effective
        (fun i ↦ θ ⟨(gaugeStripTrack ha (by omega) hx hy true i).val,
          by rw [hR]; exact (gaugeStripTrack ha (by omega) hx hy true i).property⟩)
        (fun i ↦ θ ⟨(gaugeStripTrack ha (by omega) hx hy false i).val,
          by rw [hR]; exact (gaugeStripTrack ha (by omega) hx hy false i).property⟩) := by
  classical
  subst R
  let R : Finset (TorusVertex L L) := torusContiguousRectangle a b (6 * (k + 1)) 7
  let effective (j : Fin (k + 1)) :=
    ((g j).1, (g j).2 (σ (nativePhysicalGateStripCenter hL hx hy g j)))
  have hSite (v : {v : TorusVertex L L // v ∈ R}) (x : IncidentEdge (torusGraph L L) v.val → Fin d) :
      nativePhysicalGateStripTensor hL a b g v.val x (σ v) =
        nativeGateStripTensor hL a b effective v.val x (0 : Fin p) := by
    have hmem := (mem_torusContiguousRectangle a b (6 * (k + 1)) 7 v.val).mp v.property
    let j : Fin (k + 1) := ⟨(v.val.1.val - a) / 6, by omega⟩
    have hj : v.val ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7 := by
      rw [mem_torusContiguousRectangle]
      dsimp [j]
      omega
    rw [nativePhysicalGateStripTensor_eq_tile hL a b g j v.val hj,
      nativeGateStripTensor_eq_tile hL a b effective j v.val hj]
    let v₀ := nativePhysicalGateStripCenter hL hx hy g j
    unfold nativePhysicalGateTileTensor
    by_cases hv : v.val = v₀.val
    · have he : v = v₀ := Subtype.ext hv
      have hcenter : v.val = (nativeGateTileCenterSite hL ((a + 6 * j.val : ℕ) : ZMod L)
          (b : ZMod L) (g j).1).val := hv
      dsimp only [effective]
      rw [ite_eq_left hcenter, congrArg σ he]
    · have hcenter : v.val ≠ (nativeGateTileCenterSite hL ((a + 6 * j.val : ℕ) : ZMod L)
          (b : ZMod L) (g j).1).val := hv
      rw [ite_eq_right hcenter, hσ j v hj hv]
      exact nativeGateTileTensor_eq_of_ne_center hL _ _ (g j).1 ((g j).2 0)
        ((effective j).2) v.val hv x 0
  dsimp only
  rw [graphOpenRegionNetwork_congr_physical R θ σ (fun _ ↦ 0) hSite]
  exact gaugeStripImplements_nativeGateStrip hL ha hx hy effective θ hθ

end PEPSProofs.GaugeGrouping
