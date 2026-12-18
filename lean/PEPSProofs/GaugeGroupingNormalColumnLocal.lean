import PEPSProofs.GaugeGroupingNormalColumnVertical

/-! Exact conditions for a contributing reference site in a long column. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

theorem longColumnTrackRow_inside {s : ℕ} {y : Fin (4*s+7)}
    (hy : y ∈ Set.range (longColumnTrackRow s)) : boundaryWirePosition s y = none := by
  obtain ⟨i,rfl⟩ := hy
  rw [boundaryWirePosition_eq_none_iff]
  change 2*s ≤ 2*s + (gateTrackRow i).val ∧ 2*s ≤ 4*s+7-1-(2*s+(gateTrackRow i).val)
  have := (gateTrackRow i).isLt
  omega

/-- The tensor in a core row supports exactly physical zero and the stated horizontal wires. -/
theorem longColumnSiteTensor_middle_iff {p d w s : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (x : Fin w) (y : Fin (4*s+7)) (q : Fin 4 → Fin d) (σ : Fin p)
    (hy : boundaryWirePosition s y = none) :
    longColumnSiteTensor hp s x y q σ ≠ 0 ↔
      σ = 0 ∧ q 0 = 0 ∧ q 2 = 0 ∧
        (if y ∈ Set.range (longColumnTrackRow s) then q 1 = q 3 else q 1 = 0 ∧ q 3 = 0) := by
  classical
  unfold longColumnSiteTensor
  dsimp only
  rw [ite_eq_left hy]
  split <;> simp_all

private theorem columnIndicator_ne_zero (P : Prop) [Decidable P] :
    (if P then (1 : ℂ) else 0) ≠ 0 ↔ P := by
  by_cases h : P <;> simp [h]

/-- A reference digit row carries the previous and next inward labels in the correct orientation. -/
theorem longColumnSiteTensor_relay_iff {p d w s : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (x : Fin w) (far : Bool) (t : Fin (2*s)) (q : Fin 4 → Fin d) (σ : Fin p) :
    let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t
    let off := boundaryWireOffset (4*s+7) far x.val 0
    longColumnSiteTensor hp s x y q σ ≠ 0 ↔
      q 1 = 0 ∧ q 3 = 0 ∧
        digitWireStep hp off t.val σ (if far then q 0 else q 2) (if far then q 2 else q 0) ∧
        (t.val % 2 ≠ off.val → σ = 0) := by
  classical
  dsimp only
  unfold longColumnSiteTensor
  dsimp only
  rw [boundaryWirePosition_axisSite (show 4*s < 4*s+7 by omega)]
  rw [ite_eq_right (Option.some_ne_none _)]
  refine Iff.trans (@columnIndicator_ne_zero _ _) ?_
  cases far <;> rfl


/-- A nonzero coefficient of a 0–1 reference site equals one. -/
theorem longColumnSiteTensor_eq_one_of_nonzero {p d w s : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (x : Fin w) (y : Fin (4*s+7)) (q : Fin 4 → Fin d) (σ : Fin p)
    (h : longColumnSiteTensor hp s x y q σ ≠ 0) : longColumnSiteTensor hp s x y q σ = 1 := by
  unfold longColumnSiteTensor at *
  dsimp only at *
  split at * <;> split at * <;> simp_all

/-- The virtual labels adjacent to a row of a long reference column. -/
def longColumnRowPorts {d s : ℕ} (Q : Fin ((4*s+7)+1) → Fin d)
    (west east : Fin (4*s+7) → Fin d) (y : Fin (4*s+7)) : Fin 4 → Fin d :=
  ![Q y.succ, east y, Q y.castSucc, west y]

/-- Contributing rows satisfy the complete digit-relay steps from both exterior ends. -/
theorem longColumn_committed_relay {p d w s : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (x : Fin w) (Q : Fin ((4*s+7)+1) → Fin d)
    (west east : Fin (4*s+7) → Fin d) (σ : Fin (4*s+7) → Fin p)
    (hQ : ∀ y, longColumnSiteTensor hp s x y (longColumnRowPorts Q west east y) (σ y) ≠ 0)
    (far : Bool) (t : Fin (2*s)) :
    digitWireStep hp (boundaryWireOffset (4*s+7) far x.val 0) t.val
      (σ (boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t))
      (Q (longColumnInwardBond s far t.castSucc)) (Q (longColumnInwardBond s far t.succ)) := by
  let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t
  have h := (longColumnSiteTensor_relay_iff hp x far t (longColumnRowPorts Q west east y) (σ y)).mp (hQ y)
  obtain ⟨hi,ho⟩ := longColumnInwardBond_row s far t
  cases far
  · exact hi ▸ ho ▸ h.2.2.1
  · exact hi ▸ ho ▸ h.2.2.1

/-- Every nonzero summand has the same vertical labels. -/
theorem longColumnVertical_unique {p d w : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (x : Fin w) (bottom top : Fin d) :
    let s := Nat.clog p d
    ∀ (Q : Fin ((4*s+7)+1) → Fin d) (west east : Fin (4*s+7) → Fin d) (σ : Fin (4*s+7) → Fin p),
    Q 0 = bottom → Q (Fin.last (4*s+7)) = top →
    (∀ y, longColumnSiteTensor (by omega) s x y (longColumnRowPorts Q west east y) (σ y) ≠ 0) →
    Q = longColumnVerticalExpected hp x.val bottom top := by
  intro s Q west east σ hbottom htop hQ
  have hside (far : Bool) (t : Fin (2*s+1)) :
      Q (longColumnInwardBond s far t) =
        longColumnVerticalExpected hp x.val bottom top (longColumnInwardBond s far t) := by
    have h0 : Q (longColumnInwardBond s far 0) = if far then top else bottom := by
      rw [longColumnInwardBond_zero]
      cases far
      · exact hbottom
      · exact htop
    rw [longColumnVerticalExpected_inward]
    exact digitRelay_eq_residual (by omega : 0 < p) _ _
      (Q ∘ longColumnInwardBond s far) (σ ∘ boundaryWireAxisSite (by omega) far) h0
      (longColumn_committed_relay (by omega) x Q west east σ hQ far) t
  funext j
  by_cases hn : j.val ≤ 2*s
  · exact hside false ⟨j.val, by omega⟩
  by_cases hf : 4*s+7-j.val ≤ 2*s
  · let t : Fin (2*s+1) := ⟨4*s+7-j.val, by omega⟩
    have hj : j = longColumnInwardBond s true t := Fin.ext (by
      have hj := j.isLt
      change j.val = 4*s+7-(4*s+7-j.val)
      omega)
    rw [hj]
    exact hside true t
  have hj := j.isLt
  let y : Fin (4*s+7) := ⟨j.val, by dsimp [s] at *; omega⟩
  have hy : boundaryWirePosition s y = none := (boundaryWirePosition_eq_none_iff y).mpr (by
    dsimp [y]
    constructor <;> omega)
  have hh := (longColumnSiteTensor_middle_iff (by omega : 0 < p) x y _ _ hy).mp (hQ y)
  rw [longColumnVerticalExpected_middle_zero hp x.val bottom top j (by omega) (by omega)]
  exact hh.2.2.1

end PEPSProofs.GaugeGrouping
