import PEPSProofs.GaugeGroupingBoundaryCoordinates
import PEPSProofs.GaugeGroupingDigitRelay
import TNLean.PEPS.TorusCommonTensorCoordinates

/-! Native boundary-site tensors, with independent copies where perpendicular paths cross. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

/-- A coordinate in the near or far strip has an inward path depth; core sites have no such path. -/
def boundaryWirePosition {n : ℕ} (s : ℕ) (z : Fin n) : Option (Bool × Fin (2 * s)) :=
  if hz : z.val < 2 * s then some (false, ⟨z.val, hz⟩)
  else if hz : n - 1 - z.val < 2 * s then some (true, ⟨n - 1 - z.val, hz⟩)
  else none

/-- The parity phase read by a wire as it moves inward from its side. -/
def boundaryWireOffset (n : ℕ) (far : Bool) (transverse : ℕ) (color : Fin 2) : Fin 2 :=
  ⟨checkerboardDigitOffset (if far then n - 1 else 0) transverse color,
    (checkerboardDigitOffset_le_one _ _ _).trans_lt (by decide)⟩

theorem boundaryWirePosition_coordinate {n s : ℕ} {z : Fin n}
    {far : Bool} {t : Fin (2 * s)} (hz : boundaryWirePosition s z = some (far, t)) :
    z.val = if far then n - 1 - t.val else t.val := by
  unfold boundaryWirePosition at hz
  split at hz
  · next h =>
    obtain ⟨rfl, ht⟩ := Prod.mk.inj (Option.some.inj hz)
    have he := congrArg Fin.val ht
    simpa only [Bool.false_eq_true, ite_false] using he
  · next h =>
    split at hz
    · next hf =>
      obtain ⟨rfl, ht⟩ := Prod.mk.inj (Option.some.inj hz)
      have he := congrArg Fin.val ht
      change n - 1 - z.val = t.val at he
      have hb := z.isLt
      simp only [ite_true]
      omega
    · contradiction

/-- Whenever the path emits, the actual site is of the assigned checkerboard color. -/
theorem boundaryWirePosition_emissionColor {n s : ℕ} (hn : 4 * s ≤ n) {z : Fin n}
    {far : Bool} {t : Fin (2 * s)} (hz : boundaryWirePosition s z = some (far, t))
    (transverse : ℕ) (color : Fin 2)
    (he : t.val % 2 = (boundaryWireOffset n far transverse color).val) :
    (z.val + transverse) % 2 = color.val := by
  let i : Fin s := ⟨t.val / 2, by have := t.isLt; omega⟩
  have ht : t.val = 2 * i.val + (boundaryWireOffset n far transverse color).val := by dsimp [i]; omega
  have hz' : z = checkerboardDigitCoordinate hn far transverse color i := by
    apply Fin.ext
    rw [boundaryWirePosition_coordinate hz, ht]
    rfl
  rw [hz', checkerboardDigitCoordinate_color]

/-- Whether an axis wire stores a physical digit at this site. -/
def boundaryWireEmits (n transverse : ℕ) (color : Fin 2) {s : ℕ}
    (path : Option (Bool × Fin (2 * s))) : Prop :=
  match path with
  | none => False
  | some (far, i) => i.val % 2 = (boundaryWireOffset n far transverse color).val

/-- At a crossing of two boundary paths, at most one path emits a digit. -/
theorem boundaryWires_not_both_emit {h w s : ℕ} (hh : 4 * s ≤ h) (hw : 4 * s ≤ w)
    (z : Fin w × Fin h) :
    ¬ (boundaryWireEmits w z.2.val 1 (boundaryWirePosition s z.1) ∧
      boundaryWireEmits h z.1.val 0 (boundaryWirePosition s z.2)) := by
  rintro ⟨hx, hy⟩
  cases hX : boundaryWirePosition s z.1 with
  | none => exact (hX ▸ hx).elim
  | some X =>
    cases hY : boundaryWirePosition s z.2 with
    | none => exact (hY ▸ hy).elim
    | some Y =>
      obtain ⟨xf, xt⟩ := X
      obtain ⟨yf, yt⟩ := Y
      rw [hX] at hx
      rw [hY] at hy
      have hOdd := boundaryWirePosition_emissionColor hw hX z.2.val 1 hx
      have hEven := boundaryWirePosition_emissionColor hh hY z.1.val 0 hy
      omega

/-- Copy or emit along one axis, or constrain both inactive ports to zero. -/
def boundaryWireConstraint {p d s : ℕ} [NeZero d] (hp : 0 < p)
    (n transverse : ℕ) (color : Fin 2) (path : Option (Bool × Fin (2 * s)))
    (physical : Fin p) (near far : Fin d) : Prop :=
  match path with
  | none => near = 0 ∧ far = 0
  | some (false, i) => digitWireStep hp (boundaryWireOffset n false transverse color) i.val physical near far
  | some (true, i) => digitWireStep hp (boundaryWireOffset n true transverse color) i.val physical far near

open Classical in
/-- The paper's two perpendicular path constraints at a local site.
Port order is north, east, south, west as in the native torus coordinates.
When there is no emission, the reference physical index is zero. -/
noncomputable def boundaryReferenceSiteTensor {h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (z : Fin w × Fin h) (v : Fin 4 → Fin d) (physical : Fin p) : ℂ :=
  let H := boundaryWirePosition s z.1
  let V := boundaryWirePosition s z.2
  if boundaryWireConstraint hp w z.2.val 1 H physical (v 3) (v 1) ∧
    boundaryWireConstraint hp h z.1.val 0 V physical (v 2) (v 0) ∧
      ((¬ boundaryWireEmits w z.2.val 1 H ∧ ¬ boundaryWireEmits h z.1.val 0 V) → physical = 0)
  then 1 else 0

theorem norm_boundaryReferenceSiteTensor_le_one {h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (z : Fin w × Fin h) (v : Fin 4 → Fin d) (physical : Fin p) :
    ‖boundaryReferenceSiteTensor hp s z v physical‖ ≤ 1 := by
  unfold boundaryReferenceSiteTensor
  dsimp only
  split <;> simp

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The actual native incident-leg tensor of a boundary-path site. -/
noncomputable def nativeBoundaryReferenceSiteTensor {h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (z : Fin w × Fin h) (v : TorusVertex L L)
    (virt : IncidentEdge (torusGraph L L) v → Fin d) (physical : Fin p) : ℂ :=
  boundaryReferenceSiteTensor hp s z (fun i ↦ virt (torusIncidentLeg v i)) physical

theorem norm_nativeBoundaryReferenceSiteTensor_le_one {h w p d : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (z : Fin w × Fin h) (v : TorusVertex L L)
    (virt : IncidentEdge (torusGraph L L) v → Fin d) (physical : Fin p) :
    ‖nativeBoundaryReferenceSiteTensor hp s z v virt physical‖ ≤ 1 :=
  norm_boundaryReferenceSiteTensor_le_one hp s z _ physical

end PEPSProofs.GaugeGrouping
