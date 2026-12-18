import PEPSProofs.CheckerboardEightWindowScore

/-! Kernel checks for both color phases. The last batch includes padding beyond
3^9. Only the original codes are used by the word decoding lemma. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem log_all (i : Fin 12) : logTest i := by
  unfold logTest
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem window_batch (c : Fin 2) (i : Fin 39) :
    readoutEightShapeCheckRange (windowTest c) (512 * i.val) 512 = true := by
  fin_cases c <;> fin_cases i
  all_goals decide +kernel

theorem windows_checked : CheckedWindows := by
  exact checked_of_batches window_batch

theorem window_bound : WindowBound := by
  exact window_of_checks log_all windows_checked

end PEPSProofs.ReadoutBorn.CheckerboardEight
