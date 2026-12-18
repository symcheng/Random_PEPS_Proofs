import PEPSProofs.GaugeGroupingStripComposition

/-! A finite sequence of nearest-neighbor two-wire gates on actual square-torus tensors. -/

open TNLean.PEPS ManyBody
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

abbrev GateTileInstruction (d : ℕ) := Bool × Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Multiply the instructions in their temporal order, with the newest gate on the left. -/
def gateStripProduct {d : ℕ} : (k : ℕ) → (Fin k → GateTileInstruction d) →
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ
  | 0, _ => 1
  | k + 1, g =>
    gateTileTrackMatrix (g (Fin.last k)).1 (g (Fin.last k)).2 *
      gateStripProduct k (fun j ↦ g j.castSucc)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Store each gate in its own six columns; its center and four incident ports
are given by the checked gate tile. -/
noncomputable def nativeGateStripTensor {p d : ℕ} (hL : 8 ≤ L) (a b : ℕ) {k : ℕ}
    (g : Fin k → GateTileInstruction d) (v : TorusVertex L L) :
    (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ :=
  let j := (v.1.val - a) / 6
  if h : j < k then
    nativeGateTileTensor hL ((a + 6 * j : ℕ) : ZMod L) (b : ZMod L)
      (g ⟨j, h⟩).1 (g ⟨j, h⟩).2 v
  else 0

theorem nativeGateStripTensor_eq_tile {p d : ℕ} (hL : 8 ≤ L) (a b : ℕ) {k : ℕ}
    (g : Fin k → GateTileInstruction d) (j : Fin k)
    (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7) :
    nativeGateStripTensor (p := p) hL a b g v =
      nativeGateTileTensor hL ((a + 6 * j.val : ℕ) : ZMod L) (b : ZMod L) (g j).1 (g j).2 v := by
  rw [mem_torusContiguousRectangle] at hv
  have hj : (v.1.val - a) / 6 = j.val := by omega
  simp only [nativeGateStripTensor, hj, dite_eq_left j.isLt]

/-- An arbitrary finite list of adjacent gates is implemented on one native strip. -/
theorem gaugeStripImplements_sequence {p d : ℕ} [NeZero p] [NeZero d] {k : ℕ}
    (hL : 8 ≤ L) {a b : ℕ} (ha : 0 < a) (hx : a + 6 * (k + 1) < L) (hy : b + 7 ≤ L)
    (g : Fin (k + 1) → GateTileInstruction d)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (hA : ∀ j : Fin (k + 1), ∀ v ∈ torusContiguousRectangle (a + 6 * j.val) b 6 7,
      A v = nativeGateTileTensor hL ((a + 6 * j.val : ℕ) : ZMod L) (b : ZMod L) (g j).1 (g j).2 v) :
    GaugeStripImplements ha (by omega : 0 < 6 * (k + 1)) hx hy A (gateStripProduct (k + 1) g) := by
  induction k with
  | zero =>
    intro θ hθ
    have hg := gaugeStripImplements_tile (p := p) hL ha (show a + 6 < L by omega) hy
      (g 0).1 (g 0).2 θ hθ
    have ht : ∀ v ∈ torusContiguousRectangle a b 6 7,
        A v = nativeGateTileTensor hL (a : ZMod L) (b : ZMod L) (g 0).1 (g 0).2 v := by
      simpa only [Fin.val_zero, mul_zero, Nat.add_zero] using hA 0
    rw [graphOpenRegionNetwork_congr_site _ θ _ ht]
    simpa only [gateStripProduct, mul_one, Fin.fin_one_eq_zero, Nat.zero_add] using hg
  | succ k ih =>
    let g₀ (j : Fin (k + 1)) := g j.castSucc
    have h₀ := ih (show a + 6 * (k + 1) < L by omega) g₀ (fun j ↦ hA j.castSucc)
    let last := g (Fin.last (k + 1))
    have hlast : ∀ v ∈ torusContiguousRectangle (a + 6 * (k + 1)) b 6 7,
        A v = nativeGateTileTensor hL ((a + 6 * (k + 1) : ℕ) : ZMod L) (b : ZMod L)
          last.1 last.2 v := hA (Fin.last (k + 1))
    have h := gaugeStripImplements_append hL ha (show 0 < 6 * (k + 1) by omega)
      (show a + 6 * (k + 1) + 6 < L by omega) hy last.1 last.2 A _ hlast h₀
    simpa only [gateStripProduct, Nat.mul_succ] using h

/-- The explicit site tensors realize the finite product of gate matrices on the torus. -/
theorem gaugeStripImplements_nativeGateStrip {p d : ℕ} [NeZero p] [NeZero d] {k : ℕ}
    (hL : 8 ≤ L) {a b : ℕ} (ha : 0 < a) (hx : a + 6 * (k + 1) < L) (hy : b + 7 ≤ L)
    (g : Fin (k + 1) → GateTileInstruction d) :
    GaugeStripImplements ha (by omega : 0 < 6 * (k + 1)) hx hy
      (nativeGateStripTensor (p := p) hL a b g) (gateStripProduct (k + 1) g) :=
  gaugeStripImplements_sequence hL ha hx hy g _ (nativeGateStripTensor_eq_tile hL a b g)

end PEPSProofs.GaugeGrouping
