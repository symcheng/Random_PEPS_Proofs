import PEPSProofs.ReadoutContourCountFiniteDLongTenReturnCertificates

/-! An unconditional eighteen-turn endpoint cap, obtained from the
checked local return factors and the packed endpoint profiles. -/

namespace PEPSProofs.ReadoutBorn.TenReturnData

private theorem recurrence_digits (h : Fin 4) :
    endpointDigitsChecked (packedEndpointCount data.next 30 19 18 data.start h) = true := by
  fin_cases h
  · change endpointDigitsChecked (packedEndpointCount data.next 30 19 18 data.start 0) = true
    rw [show packedEndpointCount data.next 30 19 18 data.start 0 = _
      from packedRoot_eq_18_0]
    exact east_digits
  · change endpointDigitsChecked (packedEndpointCount data.next 30 19 18 data.start 1) = true
    rw [show packedEndpointCount data.next 30 19 18 data.start 1 = _
      from packedRoot_eq_18_1]
    exact north_digits
  · change endpointDigitsChecked (packedEndpointCount data.next 30 19 18 data.start 2) = true
    rw [show packedEndpointCount data.next 30 19 18 data.start 2 = _
      from packedRoot_eq_18_2]
    exact west_digits
  · change endpointDigitsChecked (packedEndpointCount data.next 30 19 18 data.start 3) = true
    rw [show packedEndpointCount data.next 30 19 18 data.start 3 = _
      from packedRoot_eq_18_3]
    exact south_digits

end PEPSProofs.ReadoutBorn.TenReturnData

namespace PEPSProofs.ReadoutBorn

/-- For every entering heading and endpoint, at most 738690 simple
eighteen-turn blocks can join them. -/
theorem eighteenSimpleTurnCompletionCard_le (heading : Fin 4) (target : ℤ × ℤ) :
    (simpleTurnCompletions 18 heading target).card ≤ 738690 := by
  let A := TenReturnData.data.toAutomaton TenReturnData.data_checked
  apply A.simpleTurnCompletions_card_le_of_packed (stride := 19) (width := 30)
    (by decide +kernel) (by decide +kernel)
  intro j hj
  change (packedEndpointCount TenReturnData.data.next 30 19 18 TenReturnData.data.start heading >>> (30 * j)) %
    2 ^ 30 ≤ 738690
  have h := TenReturnData.recurrence_digits heading
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))

/-- Closing-block input for the manuscript-radius candidate certificate. -/
theorem manuscript_eighteen_turn_cap (heading : Fin 4) (target : ℤ × ℤ) :
    (simpleTurnCompletions 18 heading target).card ≤ 756258 :=
  (eighteenSimpleTurnCompletionCard_le heading target).trans (by decide)

end PEPSProofs.ReadoutBorn
