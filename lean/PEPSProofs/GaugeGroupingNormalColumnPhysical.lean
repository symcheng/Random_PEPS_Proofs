import PEPSProofs.GaugeGroupingNormalColumnLocal

/-! Exact physical output and horizontal support of any contributing long reference column. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

/-- The emission depth in the wire and the designated physical digit row coincide. -/
theorem longColumnDigitSites_axis {s x : ℕ} (far : Bool) (j : Fin s) :
    longColumnDigitSites s x (far,j) =
      boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far
        (digitEmissionIndex (boundaryWireOffset (4*s+7) far x 0) j) := rfl

/-- A native row with a relay position is its corresponding coordinate-axis site. -/
theorem longColumnAxis_of_position {s : ℕ} {y : Fin (4*s+7)}
    {far : Bool} {t : Fin (2*s)} (h : boundaryWirePosition s y = some (far,t)) :
    y = boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t :=
  Fin.ext (boundaryWirePosition_coordinate h)

/-- Every emitting relay row appears among the physical digit sites. -/
theorem longColumnDigitSites_of_emit {s x : ℕ} (far : Bool) (t : Fin (2*s))
    (h : t.val % 2 = (boundaryWireOffset (4*s+7) far x 0).val) :
    ∃ j, longColumnDigitSites s x (far,j) =
      boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t := by
  let j : Fin s := ⟨t.val/2, by have := t.isLt; omega⟩
  refine ⟨j, ?_⟩
  rw [longColumnDigitSites_axis]
  congr 1
  apply Fin.ext
  dsimp [digitEmissionIndex, j]
  omega

/-- The physical digit state is zero at every row that is not designated to emit. -/
theorem longColumnPhysicalDigits_off {p d : ℕ} [NeZero p] (hp : 2 ≤ p)
    (x : ℕ) (bottom top : Fin d) (y : Fin (4*Nat.clog p d+7))
    (hy : y ∉ Set.range (longColumnDigitSites (Nat.clog p d) x)) :
    longColumnPhysicalDigits hp x bottom top y = 0 := by
  change Function.extend (longColumnDigitSites (Nat.clog p d) x)
    (boundaryDigitsEmbedding Bool hp (fun side ↦ if side then top else bottom)) (fun _ ↦ 0) y = 0
  exact Function.extend_apply' _ _ _ hy

/-- All nonzero terms record the same column physical word and preserve the allowed
part of the west virtual boundary exactly. -/
theorem longColumn_output_unique {p d w : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (x : Fin w) (bottom top : Fin d) :
    let s := Nat.clog p d
    ∀ (Q : Fin ((4*s+7)+1) → Fin d) (west east : Fin (4*s+7) → Fin d) (σ : Fin (4*s+7) → Fin p),
    Q 0 = bottom → Q (Fin.last (4*s+7)) = top →
    (∀ y, longColumnSiteTensor (by omega) s x y (longColumnRowPorts Q west east y) (σ y) ≠ 0) →
    LongColumnSupported (s := s) west ∧ east = west ∧ σ = longColumnPhysicalDigits hp x.val bottom top := by
  intro s Q west east σ hbottom htop hQ
  have hm (y : Fin (4*s+7)) (hy : boundaryWirePosition s y = none) :
      σ y = 0 ∧ (if y ∈ Set.range (longColumnTrackRow s) then east y = west y
        else east y = 0 ∧ west y = 0) := by
    have h := (longColumnSiteTensor_middle_iff (by omega : 0 < p) x y (longColumnRowPorts Q west east y)
      (σ y) hy).mp (hQ y)
    exact ⟨h.1,h.2.2.2⟩
  have hf (far : Bool) (t : Fin (2*s)) :
      let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t
      east y = 0 ∧ west y = 0 ∧
        (t.val % 2 ≠ (boundaryWireOffset (4*s+7) far x.val 0).val → σ y = 0) := by
    dsimp only
    let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t
    have h := (longColumnSiteTensor_relay_iff (by omega : 0 < p) x far t
      (longColumnRowPorts Q west east y) (σ y)).mp (hQ y)
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  have hzero (y : Fin (4*s+7)) (hy : y ∉ Set.range (longColumnTrackRow s)) :
      east y = 0 ∧ west y = 0 := by
    cases hpY : boundaryWirePosition s y with
    | none =>
      have h := (hm y hpY).2
      rwa [ite_eq_right hy] at h
    | some Y =>
      obtain ⟨far,t⟩ := Y
      rw [longColumnAxis_of_position hpY]
      exact ⟨(hf far t).1,(hf far t).2.1⟩
  refine ⟨fun y hy ↦ (hzero y hy).2, ?_, ?_⟩
  · funext y
    by_cases hy : y ∈ Set.range (longColumnTrackRow s)
    · have h := (hm y (longColumnTrackRow_inside hy)).2
      rwa [ite_eq_left hy] at h
    · exact (hzero y hy).1.trans (hzero y hy).2.symm
  · funext y
    by_cases hy : y ∈ Set.range (longColumnDigitSites s x.val)
    · obtain ⟨⟨far,j⟩,rfl⟩ := hy
      rw [show longColumnPhysicalDigits hp x.val bottom top (longColumnDigitSites s x.val (far,j)) =
          encodedDigits hp (if far then top else bottom) j from
        boundaryDigitsSiteEmbedding_apply_site hp _ _ far j]
      rw [longColumnDigitSites_axis]
      have h0 : Q (longColumnInwardBond s far 0) = if far then top else bottom := by
        rw [longColumnInwardBond_zero]
        cases far
        · exact hbottom
        · exact htop
      exact digitRelay_emit_eq_digit hp _ _
        (Q ∘ longColumnInwardBond s far) (σ ∘ boundaryWireAxisSite (by omega) far) h0
        (longColumn_committed_relay (by omega) x Q west east σ hQ far) j
    · rw [longColumnPhysicalDigits_off hp x.val bottom top y hy]
      cases hpY : boundaryWirePosition s y with
      | none => exact (hm y hpY).1
      | some Y =>
        obtain ⟨far,t⟩ := Y
        have hay := longColumnAxis_of_position hpY
        rw [hay]
        apply (hf far t).2.2
        intro ht
        obtain ⟨j,hj⟩ := longColumnDigitSites_of_emit far t ht
        exact hy ⟨(far,j),hj.trans hay.symm⟩

end PEPSProofs.GaugeGrouping
