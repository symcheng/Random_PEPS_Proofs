import PEPSProofs.CheckerboardSixDimerWick
import PEPSProofs.CheckerboardSixDimerZero

/-! Close the two-gift remainder and combine all eighteen six-row angular bounds. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem wickTwo_p3 : ∀ (j : Fin 3) (i : Fin 13),
    let k := 12 + i.val
    max (sixWickTwo 0 j k (sixBellRows k)) 0 = (sixDimerRow 0 j 2).raw k := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem wickTwo_p4 : ∀ (j : Fin 3) (i : Fin 13),
    let k := 12 + i.val
    max (sixWickTwo 1 j k (sixBellRows k)) 0 = (sixDimerRow 1 j 2).raw k := by
  decide +kernel

theorem sixDimer_two_angle (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 2) ≤
      ENNReal.ofReal ((sixDimerRow p j 2).target : ℝ) := by
  apply sixDimer_two_angle_of_high
  intro k hlo hhi
  rw [← sixWickTwo_eq, sixBellRows_eq k hhi]
  let i : Fin 13 := ⟨k - 12, by omega⟩
  rw [show k = 12 + i.val by dsimp [i]; omega]
  fin_cases p
  · exact wickTwo_p3 j i
  · exact wickTwo_p4 j i

/-- Angular part of the six-row dimer bound for each of the two
physical rows, three white widths, and all three gift counts. -/
theorem sixDimer_angle (p : Fin 2) (j g : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 g) ≤
      ENNReal.ofReal ((sixDimerRow p j g).target : ℝ) := by
  fin_cases g
  · exact sixDimer_zero_angle p j
  · exact sixDimer_one_angle p j
  · exact sixDimer_two_angle p j

end PEPSProofs.ReadoutBorn
