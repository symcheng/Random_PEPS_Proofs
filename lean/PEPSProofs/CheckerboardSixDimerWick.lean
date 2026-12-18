import PEPSProofs.CheckerboardSixDimerTwo
import PEPSProofs.CheckerboardSixBellRows
import PEPSProofs.CheckerboardSixWick2x6
import PEPSProofs.CheckerboardSixWick6x18
import PEPSProofs.CheckerboardSixWick6x108
import PEPSProofs.CheckerboardSixWick6x648
import PEPSProofs.CheckerboardSixWick6x24
import PEPSProofs.CheckerboardSixWick6x144
import PEPSProofs.CheckerboardSixWick6x864

/-! Reuse the same checked trace trees in both gift counts. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

def sixWhiteTree (p : Fin 2) (j : Fin 3) : WickTree :=
  match p, j with
  | 0, 0 => sixWick6x18
  | 0, 1 => sixWick6x108
  | 0, 2 => sixWick6x648
  | 1, 0 => sixWick6x24
  | 1, 1 => sixWick6x144
  | 1, 2 => sixWick6x864

theorem sixWhiteTree_checked (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (sixWhiteTree p j).all (WickTree.check 6 b (sixWhiteTree p j)) = true := by
  fin_cases p <;> fin_cases j
  · exact sixWick6x18_checked
  · exact sixWick6x108_checked
  · exact sixWick6x648_checked
  · exact sixWick6x24_checked
  · exact sixWick6x144_checked
  · exact sixWick6x864_checked

def sixWhiteTrace (p : Fin 2) (j : Fin 3) (rs : List ℕ) : ℚ :=
  (sixWhiteTree p j).trace 6 ((3 + p.val) * 6 ^ (j.val + 1)) rs

theorem sixWhiteTrace_eq (p : Fin 2) (j : Fin 3) (rs : List ℕ) :
    sixWhiteTrace p j rs = dimerCachedTraceTable 6 ((3 + p.val) * 6 ^ (j.val + 1)) rs := by
  have hb : 6 ≤ (3 + p.val) * 6 ^ (j.val + 1) := by
    have h : 3 * 6 ^ 1 ≤ (3 + p.val) * 6 ^ (j.val + 1) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rw [sixWhiteTrace, WickTree.trace_eq _ (by decide) hb (sixWhiteTree_checked p j),
    dimerCachedTraceTable_eq]

theorem sixGiftTrace_eq (rs : List ℕ) :
    sixWick2x6.trace 2 6 rs = dimerCachedTraceTable 2 6 rs := by
  rw [WickTree.trace_eq _ (by decide) (by decide) sixWick2x6_checked, dimerCachedTraceTable_eq]

def sixWickOne (p : Fin 2) (j : Fin 3) (k : ℕ) (rows : List (List ℕ × ℚ)) : ℚ :=
  let value (rs : List ℕ) := sixWhiteTrace p j rs * sixWick2x6.trace 2 6 rs
  (12 : ℚ) ^ k * k.factorial / ((72 : ℕ).ascFactorial k : ℚ) *
    (rows.map (fun r ↦ r.2 * value r.1)).sum

theorem sixWickOne_eq (p : Fin 2) (j : Fin 3) (k : ℕ) :
    sixWickOne p j k (dimerFastBellRows 6 k) =
      sixDimerOneMomentQ ((3 + p.val) * 6 ^ (j.val + 1)) k := by
  simp only [sixWickOne, sixWhiteTrace_eq, sixGiftTrace_eq]
  rfl

def sixWickTwo (p : Fin 2) (j : Fin 3) (k : ℕ) (rows : List (List ℕ × ℚ)) : ℚ :=
  let value (rs : List ℕ) := sixWhiteTrace p j rs * sixWick2x6.trace 2 6 rs ^ 2
  (24 : ℚ) ^ k * k.factorial / ((144 : ℕ).ascFactorial k : ℚ) *
    (rows.map (fun r ↦ r.2 * value r.1)).sum

theorem sixWickTwo_eq (p : Fin 2) (j : Fin 3) (k : ℕ) :
    sixWickTwo p j k (dimerFastBellRows 6 k) =
      sixDimerTwoMomentQ ((3 + p.val) * 6 ^ (j.val + 1)) k := by
  simp only [sixWickTwo, sixWhiteTrace_eq, sixGiftTrace_eq]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem wickOne_p3 : ∀ (j : Fin 3) (i : Fin 13),
    let k := 12 + i.val
    max (sixWickOne 0 j k (sixBellRows k)) 0 = (sixDimerRow 0 j 1).raw k := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem wickOne_p4 : ∀ (j : Fin 3) (i : Fin 13),
    let k := 12 + i.val
    max (sixWickOne 1 j k (sixBellRows k)) 0 = (sixDimerRow 1 j 1).raw k := by
  decide +kernel

theorem sixDimer_one_angle (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 1) ≤
      ENNReal.ofReal ((sixDimerRow p j 1).target : ℝ) := by
  apply sixDimer_one_angle_of_high
  intro k hlo hhi
  rw [← sixWickOne_eq, sixBellRows_eq k hhi]
  let i : Fin 13 := ⟨k - 12, by omega⟩
  rw [show k = 12 + i.val by dsimp [i]; omega]
  fin_cases p
  · exact wickOne_p3 j i
  · exact wickOne_p4 j i

end PEPSProofs.ReadoutBorn
