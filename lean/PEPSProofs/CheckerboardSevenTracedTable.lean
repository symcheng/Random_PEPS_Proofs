import PEPSProofs.CheckerboardSevenTracedDimer
import PEPSProofs.CheckerboardSevenTracedLaw
import PEPSProofs.CheckerboardSevenBondTracePrice

/-! All three fully traced inverse moments for a dimer, including larger Gaussian arrays.
The statement concerns the independent inputs of the numerical certificate. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

open CheckerboardSeven (tracedTarget small_trace)
open SevenDimerCertificate (dimerBlock)

theorem zero_rows {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) (i j : Fin 3) :
    readoutDimerDimensionMoment a b 7 (8 / 3) ≤
      ENNReal.ofReal (tracedTarget (dimerBlock i j) 0 : ℝ) := by
  exact (readoutDimerDimensionMoment_mono (by decide) (by decide) (by decide) ha hb le_rfl
    (by norm_num : (1 : ℝ) ≤ 8/3)).trans small_trace

def Prices (a b : ℕ) (i j : Fin 3) : Prop :=
  readoutDimerDimensionMoment a b 7 (8 / 3) ≤
    ENNReal.ofReal (tracedTarget (dimerBlock i j) 0 : ℝ) ∧
  (∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ)))
    ∂singleGiftDimerNativeLawWithRows a b) ≤
    ENNReal.ofReal (tracedTarget (dimerBlock i j) 1 : ℝ) ∧
  (∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ)))
    ∂twoDonorDimerNativeLaw a b) ≤
    ENNReal.ofReal (tracedTarget (dimerBlock i j) 2 : ℝ)

theorem all_rows {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) (i j : Fin 3) :
    Prices a b i j := by
  have hq : (1 : ℝ) ≤ 8 / 3 := by norm_num
  exact ⟨zero_rows ha hb i j,
    (one_mono hq (by decide) (by decide) ha hb).trans (one_target i j),
    (two_mono hq (by decide) (by decide) ha hb).trans (two_target i j)⟩

/-- Doubling the mixed table's black row count traces its physical qubit.
The bounds include every legal receipt count for every pair of slots. -/
theorem traced_table (i j : Fin 3) :
    Prices (2 * (dimerBlock i j).rows) (dimerBlock i j).columns i j := by
  apply all_rows
  · change 14 ≤ 2 * (1 * 7 ^ (i.val + 1))
    fin_cases i <;> decide
  · change 14 ≤ 1 * (2 * 7 ^ (j.val + 1))
    fin_cases j <;> decide

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
