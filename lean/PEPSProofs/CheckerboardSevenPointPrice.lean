import PEPSProofs.CheckerboardSevenPointCount
import PEPSProofs.CheckerboardSevenTracedMixed

/-! Connect each allowed singleton profile to the mixed and fully traced tariffs. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {b : CheckerboardSevenBlock} {k : ℕ}

theorem point_tariffs :
    ∀ (b : CheckerboardSevenBlock) (k : Fin 3),
      b.internalEdge = 0 → k.val ≤ b.capacity →
      1 ≤ tracedTarget b k.val ∧ tracedTarget b k.val ≤ checkerboardSevenInverseEndpoint b k.val := by
  decide +kernel

theorem point_capacity (hs : b.internalEdge = 0) (hk : k ≤ b.capacity) : k ≤ 2 := by
  rcases b with i | j | ij
  · change k ≤ 1 * (4 - (i.val + 2) - 0) at hk
    omega
  · change k ≤ 0 * _ at hk
    rw [zero_mul] at hk
    omega
  · contradiction

theorem point_le (hs : b.internalEdge = 0) (hk : k ≤ b.capacity) :
    1 ≤ ENNReal.ofReal (tracedTarget b k : ℝ) ∧
      ENNReal.ofReal (tracedTarget b k : ℝ) ≤
        ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ) := by
  have hc := point_capacity hs hk
  obtain ⟨hl,hr⟩ := point_tariffs b ⟨k,by omega⟩ hs hk
  exact ⟨ENNReal.one_le_ofReal.mpr (by exact_mod_cast hl),
    ENNReal.ofReal_le_ofReal (by exact_mod_cast hr)⟩

theorem traced_point_price (hs : b.internalEdge = 0) (hk : k ≤ b.capacity) :
    singleMoment (2 * 7 ^ b.firstEarlier) k ≤ ENNReal.ofReal (tracedTarget b k : ℝ) := by
  simpa only [nativeTrace, ite_eq_left hs] using native_bound b hk

theorem mixed_point_price (hs : b.internalEdge = 0) (hk : k ≤ b.capacity)
    (q : Option (Fin 2)) (hq : q = none ∨ b.blackCount = 1) :
    singleMoment (rowCount q * 7 ^ b.firstEarlier) k ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ) := by
  cases q with
  | none => exact (traced_point_price hs hk).trans (point_le hs hk).2
  | some p =>
    have h := hq.resolve_left (by simp)
    simpa only [nativeMixed, ite_eq_left hs, CheckerboardSevenBlock.rows, h,
      one_ne_zero, ite_false, rowCount, Option.elim_some] using mixed_single b hs hk

end PEPSProofs.ReadoutBorn.SevenBoundary
