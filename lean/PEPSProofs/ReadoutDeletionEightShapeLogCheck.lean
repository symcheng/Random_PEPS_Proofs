import PEPSProofs.ReadoutDeletionEightShapeData
import PEPSProofs.ReadoutDeletionEightShapeLog

/-! Kernel-check each supplied rounded logarithm interval against the
rational tail bound. The constants at indices zero through nine follow the
order of the local score; the next 81 and 729 indices are tile marginals. -/

namespace PEPSProofs.ReadoutBorn

def readoutEightShapeLogArgument (i : ℕ) : ℚ :=
  if i < 10 then
    (#[1042 / 4000, 1335 / 1042, 6, 10546 / 10000, 1025 / 1000,
        (131 / 100) / ((10546 / 10000) * (1025 / 1000)),
        1 + (231 / 1000) * (35118 / 1000000), 739 / 2000, 99 / 100, 231 / 1000] : Array ℚ)[i]!
  else if i < 91 then
    (readoutEightTileMarginal22[i - 10]! : ℚ) / readoutEightTileMassDen22
  else
    (readoutEightTileMarginal23[i - 91]! : ℚ) / readoutEightTileMassDen23

def readoutEightShapeLogWitnessCheck (i : ℕ) : Bool :=
  let x := readoutEightShapeLogArgument i
  let w := readoutEightShapeLogData[i]!
  let r := readoutEightLogBounds x w.shift
  decide (1 ≤ x / (2 : ℚ) ^ w.shift ∧
    (w.lower : ℚ) ≤ 10000000000 * r.1 ∧
    10000000000 * r.2 ≤ (w.upper : ℚ))

theorem readoutEight_shapeLogWitness_sound {i : ℕ} (h : readoutEightShapeLogWitnessCheck i = true) :
    let w := readoutEightShapeLogData[i]!
    let x := readoutEightShapeLogArgument i
    (w.lower : ℝ) ≤ 10000000000 * Real.log x ∧
      10000000000 * Real.log x ≤ (w.upper : ℝ) := by
  let w := readoutEightShapeLogData[i]!
  let x := readoutEightShapeLogArgument i
  let r := readoutEightLogBounds x w.shift
  have hWitness : 1 ≤ x / (2 : ℚ) ^ w.shift ∧
      (w.lower : ℚ) ≤ 10000000000 * r.1 ∧
      10000000000 * r.2 ≤ (w.upper : ℚ) := of_decide_eq_true h
  have hLow : (w.lower : ℝ) ≤ 10000000000 * (r.1 : ℝ) := by exact_mod_cast hWitness.2.1
  have hHigh : 10000000000 * (r.2 : ℝ) ≤ (w.upper : ℝ) := by exact_mod_cast hWitness.2.2
  have hBounds := readoutEight_logBounds_enclosed x w.shift hWitness.1
  change (r.1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ (r.2 : ℝ) at hBounds
  change (w.lower : ℝ) ≤ 10000000000 * Real.log x ∧ 10000000000 * Real.log x ≤ (w.upper : ℝ)
  exact ⟨hLow.trans (mul_le_mul_of_nonneg_left hBounds.1 (by norm_num)),
    (mul_le_mul_of_nonneg_left hBounds.2 (by norm_num)).trans hHigh⟩

/-- Verify a contiguous piece without traversing the full enumeration. -/
def readoutEightShapeCheckRange (test : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all fun j ↦ test (start + j)

theorem readoutEight_shapeCheckRange_sound (test : ℕ → Bool) {start count i : ℕ}
    (h : readoutEightShapeCheckRange test start count = true)
    (hstart : start ≤ i) (hfinish : i < start + count) : test i = true := by
  have hEach := List.all_eq_true.mp h
  have hIndex := hEach (i - start) (List.mem_range.mpr (by omega : i - start < count))
  rwa [Nat.add_sub_of_le hstart] at hIndex

end PEPSProofs.ReadoutBorn
