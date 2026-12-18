import PEPSProofs.GaugeGroupingNormalColumnPhysical

/-! The expected reference column labels satisfy every native row constraint. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

private theorem longColumnDigitSites_path {s x : ℕ} (far : Bool) (j : Fin s) :
    boundaryWirePosition s (longColumnDigitSites s x (far,j)) =
      some (far, digitEmissionIndex (boundaryWireOffset (4*s+7) far x 0) j) := by
  rw [longColumnDigitSites_axis, boundaryWirePosition_axisSite (show 4*s < 4*s+7 by omega)]

private theorem longColumnPhysicalDigits_relayCopy {p d : ℕ} [NeZero p] (hp : 2 ≤ p) (x : ℕ)
    (bottom top : Fin d) (far : Bool) (t : Fin (2*Nat.clog p d)) :
    let s := Nat.clog p d
    t.val % 2 ≠ (boundaryWireOffset (4*s+7) far x 0).val →
    longColumnPhysicalDigits hp x bottom top (boundaryWireAxisSite (by omega) far t) = 0 := by
  intro s h
  apply longColumnPhysicalDigits_off
  rintro ⟨⟨side,j⟩,he⟩
  have hleft := longColumnDigitSites_path (s := s) (x := x) side j
  rw [he, boundaryWirePosition_axisSite (show 4*s < 4*s+7 by omega)] at hleft
  obtain ⟨rfl,ht⟩ := Prod.mk.inj (Option.some.inj hleft)
  apply h
  rw [ht]
  change (2*j.val+(boundaryWireOffset (4*s+7) far x 0).val) % 2 =
    (boundaryWireOffset (4*s+7) far x 0).val
  have := (boundaryWireOffset (4*s+7) far x 0).isLt
  omega

/-- The expected label and output assignment contributes coefficient one on every row. -/
theorem longColumnSiteTensor_expected {p d w : ℕ} [NeZero p] [NeZero d]
    (hp : 2 ≤ p) (x : Fin w) (bottom top : Fin d) :
    let s := Nat.clog p d
    ∀ (west : Fin (4*s+7) → Fin d), LongColumnSupported (s := s) west →
    ∀ y, longColumnSiteTensor (by omega) s x y
      (longColumnRowPorts (longColumnVerticalExpected hp x.val bottom top) west west y)
      (longColumnPhysicalDigits hp x.val bottom top y) = 1 := by
  intro s west hwest y
  let Q := longColumnVerticalExpected hp x.val bottom top
  let σ := longColumnPhysicalDigits hp x.val bottom top
  apply longColumnSiteTensor_eq_one_of_nonzero
  cases hy : boundaryWirePosition s y with
  | none =>
    apply (longColumnSiteTensor_middle_iff (by omega : 0 < p) x y _ _ hy).mpr
    obtain ⟨hnear,hfar⟩ := (boundaryWirePosition_eq_none_iff y).mp hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply longColumnPhysicalDigits_off
      rintro ⟨⟨far,j⟩,he⟩
      rw [← he, longColumnDigitSites_path] at hy
      contradiction
    · exact longColumnVerticalExpected_middle_zero hp x.val bottom top y.succ (by
        change 2*s ≤ y.val + 1
        omega) (by change 2*s ≤ 4*s+7-(y.val+1); omega)
    · exact longColumnVerticalExpected_middle_zero hp x.val bottom top y.castSucc hnear
        (by change 2*s ≤ 4*s+7-y.val; omega)
    · by_cases hactive : y ∈ Set.range (longColumnTrackRow s)
      · rw [ite_eq_left hactive]
        rfl
      · rw [ite_eq_right hactive]
        exact ⟨hwest y hactive,hwest y hactive⟩
  | some Y =>
    obtain ⟨far,t⟩ := Y
    have hey := longColumnAxis_of_position hy
    have hout : y ∉ Set.range (longColumnTrackRow s) := fun he ↦
      Option.some_ne_none _ (hy.symm.trans (longColumnTrackRow_inside he))
    have hw := hwest y hout
    rw [hey]
    apply (longColumnSiteTensor_relay_iff (by omega : 0 < p) x far t _ _).mpr
    have h0 (j : Fin s) : σ (boundaryWireAxisSite (by omega) far
        (digitEmissionIndex (boundaryWireOffset (4*s+7) far x.val 0) j)) =
        encodedDigits hp (if far then top else bottom) j := by
      rw [← longColumnDigitSites_axis]
      exact boundaryDigitsSiteEmbedding_apply_site hp _ _ far j
    have hstep := digitRelayAssignment_step hp (boundaryWireOffset (4*s+7) far x.val 0)
      (if far then top else bottom) (σ ∘ boundaryWireAxisSite (by omega) far) h0 t
    obtain ⟨hinput,houtput⟩ := longColumnInwardBond_row s far t
    have hr : digitWireStep (by omega) (boundaryWireOffset (4*s+7) far x.val 0) t.val
        (σ (boundaryWireAxisSite (by omega) far t)) (Q (longColumnInwardBond s far t.castSucc))
          (Q (longColumnInwardBond s far t.succ)) := by
      unfold Q
      rw [longColumnVerticalExpected_inward, longColumnVerticalExpected_inward]
      exact hstep
    refine ⟨?_, ?_, ?_, longColumnPhysicalDigits_relayCopy hp x.val bottom top far t⟩
    · exact hey ▸ hw
    · exact hey ▸ hw
    · cases far
      · let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) false t
        have hi : y.castSucc = longColumnInwardBond s false t.castSucc := hinput
        have ho : y.succ = longColumnInwardBond s false t.succ := houtput
        change digitWireStep (by omega) _ t.val (σ y) (Q y.castSucc) (Q y.succ)
        rw [hi,ho]
        exact hr
      · let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) true t
        have hi : y.succ = longColumnInwardBond s true t.castSucc := hinput
        have ho : y.castSucc = longColumnInwardBond s true t.succ := houtput
        change digitWireStep (by omega) _ t.val (σ y) (Q y.succ) (Q y.castSucc)
        rw [hi,ho]
        exact hr

end PEPSProofs.GaugeGrouping
