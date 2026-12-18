import PEPSProofs.CheckerboardNineWindowData

/-! Check all 3^9 ternary words, including the all-free word. Checking every
orientation avoids assuming the score is invariant on each symmetry class. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

set_option maxHeartbeats 0 in
theorem log_all (i : Fin 13) : logTest i := by
  unfold logTest
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem window_batch (i : Fin 39) :
    readoutEightShapeCheckRange windowTest (512 * i.val) 512 = true := by
  fin_cases i
  all_goals decide +kernel

theorem window_all (code : ℕ) (hc : code < 19683) : windowTest code = true := by
  have hb : code / 512 < 39 := by omega
  have h : readoutEightShapeCheckRange windowTest (512 * (code / 512)) 512 = true :=
    window_batch ⟨code / 512, hb⟩
  exact readoutEight_shapeCheckRange_sound windowTest h (by omega) (by omega)

theorem window_score (w : ReadoutEightWindow) (hw : readoutEightWindowValid w = true) :
    score w ≤ 1 / 1000000 := by
  let code := readoutEightWordCode w
  have h := window_all code.val (by exact code.isLt)
  have he : readoutEightWordDecode code.val = w := funext (readoutEight_wordDecode_code w)
  simp only [windowTest, he, hw, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact score_le w log_all h

end PEPSProofs.ReadoutBorn.CheckerboardNine
