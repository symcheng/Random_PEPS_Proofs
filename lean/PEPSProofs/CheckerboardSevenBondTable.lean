import PEPSProofs.CheckerboardSevenBondBatches

/-! Full kernel enumeration of the D=7 window test. Each group covers 729 codes in 27 separate reductions. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem windowGroup00 : groupChecks 0 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup01 : groupChecks 1 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup02 : groupChecks 2 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup03 : groupChecks 3 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup04 : groupChecks 4 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup05 : groupChecks 5 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup06 : groupChecks 6 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup07 : groupChecks 7 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup08 : groupChecks 8 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup09 : groupChecks 9 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup10 : groupChecks 10 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup11 : groupChecks 11 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup12 : groupChecks 12 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup13 : groupChecks 13 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup14 : groupChecks 14 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup15 : groupChecks 15 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup16 : groupChecks 16 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup17 : groupChecks 17 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup18 : groupChecks 18 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup19 : groupChecks 19 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup20 : groupChecks 20 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup21 : groupChecks 21 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup22 : groupChecks 22 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup23 : groupChecks 23 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup24 : groupChecks 24 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup25 : groupChecks 25 := by
  intro j
  fin_cases j <;> decide +kernel

theorem windowGroup26 : groupChecks 26 := by
  intro j
  fin_cases j <;> decide +kernel

theorem all_window_groups (g : Fin 27) : groupChecks g := by
  fin_cases g
  · exact windowGroup00
  · exact windowGroup01
  · exact windowGroup02
  · exact windowGroup03
  · exact windowGroup04
  · exact windowGroup05
  · exact windowGroup06
  · exact windowGroup07
  · exact windowGroup08
  · exact windowGroup09
  · exact windowGroup10
  · exact windowGroup11
  · exact windowGroup12
  · exact windowGroup13
  · exact windowGroup14
  · exact windowGroup15
  · exact windowGroup16
  · exact windowGroup17
  · exact windowGroup18
  · exact windowGroup19
  · exact windowGroup20
  · exact windowGroup21
  · exact windowGroup22
  · exact windowGroup23
  · exact windowGroup24
  · exact windowGroup25
  · exact windowGroup26

theorem seven_windows : SevenWindowChecks := by
  exact windows_of_groups all_window_groups

theorem joint_after_windows {K : ℝ}
    (hs : SpinChecks) (hp : PolygonCounts) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  exact joint_of_certificate hs hp seven_windows hc

end PEPSProofs.ReadoutBorn.CheckerboardSeven
