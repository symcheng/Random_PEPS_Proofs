import PEPSProofs.CheckerboardSevenTracedOperations
import PEPSProofs.CheckerboardSevenGiftMoments
import PEPSProofs.CheckerboardSevenTwoGiftEndpoint
import PEPSProofs.CheckerboardSevenDimerSmallEndpoints

/-! Use the mixed and traced native Gaussian laws with the same block and incoming gift count. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

open CheckerboardSeven (operationCharge)
open SevenDimerCertificate (dimerBlock all_gaussianDimer_noGifts_endpoints)

def nativeMixed (b : CheckerboardSevenBlock) (h : ℕ) : ℝ≥0∞ :=
  if b.internalEdge = 0 then singleMoment b.rows h else dimerMoment b.rows b.columns h

theorem mixed_single (b : CheckerboardSevenBlock) (hs : b.internalEdge = 0) {h : ℕ}
    (hh : h ≤ b.capacity) :
    nativeMixed b h ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b h : ℝ) := by
  rw [nativeMixed, ite_eq_left hs]
  by_cases hz : h = 0
  · subst h
    exact checkerboardSeven_gaussianSingleton_noGifts_endpoint b hs
  rcases b with i | i | ij
  · change h ≤ 1 * (4 - (i.val + 2) - 0) at hh
    have hi : i.val ≤ 1 := by omega
    by_cases h1 : h = 1
    · subst h
      exact native_singleGift_endpoint i hi
    have h2 : h = 2 := by omega
    have hi0 : i = 0 := by omega
    subst h i
    exact native_twoGift_endpoint
  · simp only [CheckerboardSevenBlock.capacity, CheckerboardSevenBlock.blackCount, zero_mul] at hh
    omega
  · cases ij
    contradiction

theorem mixed_zero (i j : Fin 3) :
    nativeMixed (dimerBlock i j) 0 ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) 0 : ℝ) := by
  let b := dimerBlock i j
  have ha : 0 < b.rows := by
    change 0 < 1 * 7 ^ (i.val + 1)
    positivity
  have hb : 0 < b.columns := by
    change 0 < 1 * (2 * 7 ^ (j.val + 1))
    positivity
  change readoutDimerDimensionMoment b.rows b.columns 7 (8 / 3) ≤ _
  rw [readoutDimerDimensionMoment_eq_frobenius ha hb (by decide) (by norm_num)]
  exact all_gaussianDimer_noGifts_endpoints i j

/-- The nine previously proved positive-receipt dimer endpoints. -/
def MixedGifts : Prop :=
  ∀ (i j : Fin 3) (h : ℕ), 0 < h → h ≤ (dimerBlock i j).capacity →
    nativeMixed (dimerBlock i j) h ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) h : ℝ)

theorem mixed_of_gifts (hg : MixedGifts) (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    nativeMixed b h ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b h : ℝ) := by
  rcases b with i | i | ⟨i, j⟩
  · exact mixed_single _ rfl hh
  · exact mixed_single _ rfl hh
  · rcases Nat.eq_zero_or_pos h with rfl | hp
    · exact mixed_zero i j
    · exact hg i j h hp hh

theorem paired_of_gifts (hg : MixedGifts) (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    nativeMixed b h ^ (3 / 8 : ℝ) * nativeTrace b h ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp (operationCharge b h : ℝ)) := by
  exact paired_native b hh (mixed_of_gifts hg b hh)

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
