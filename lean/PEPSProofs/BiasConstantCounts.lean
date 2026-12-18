import PEPSProofs.BiasConstantContour
import PEPSProofs.BiasConstantContourRate
import PEPSProofs.BiasConstantInterpolation
import PEPSProofs.BiasConstantRingEdges

/-! The contour interpolation in `bias:prop:partialsix`. Interpolate
normalized sums over all supports of a fixed size. No extra polynomial
factor for the choices of the perimeter or multiplicity is needed. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

def excess (S : Finset (TorusVertex L L)) : ℕ :=
  supportBoundaryCount (torusGraph L L) S - (neighborhoodRing (torusGraph L L) S).card

def countTerm (f : ℕ → ℕ → ℕ → ℝ) (S : Finset (TorusVertex L L)) : ℝ :=
  f S.card (supportBoundaryCount (torusGraph L L) S) (excess S)

def countScale (A H : ℝ) (m n : ℕ) : ℝ :=
  A * (contourPrefactor n * (H ^ ((m : ℝ)⁻¹)) ^ n)

/-- Uniform rooted count, with the polynomial prefactor and seam cost
of the manuscript. Each count can have its own constants. -/
def CountBound (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ A H : ℝ, 0 < A ∧ 1 ≤ H ∧
    ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
      ∀ (v : TorusVertex m m) (n : ℕ),
        (∑ S : RootedTorusSupport v n, countTerm f S.val) ≤ countScale A H m n

abbrev AreaCount := CountBound (fun n _ _ ↦ areaWeight n)
abbrev TurnCount := CountBound turnWeight
abbrev RowCount := CountBound rowWeight

private theorem countScale_mono {A B H J : ℝ} (ha : 0 < A) (hh : 1 ≤ H)
    (hab : A ≤ B) (hhj : H ≤ J) (m n : ℕ) : countScale A H m n ≤ countScale B J m n := by
  have ht : 0 < H := by linarith
  have hj : 0 < J := ht.trans_le hhj
  unfold countScale contourPrefactor
  have hb : 0 < B := ha.trans_le hab
  gcongr

variable [Fact (2 < L)]

private theorem weighted_rate {v : TorusVertex L L} {n : ℕ} (S : RootedTorusSupport v n) :
    weight S.val ≤ (0.99 : ℝ) ^ n *
      (countTerm (fun n _ _ ↦ areaWeight n) S.val ^ (0.671 : ℝ) *
       countTerm turnWeight S.val ^ (0.095 : ℝ) *
       countTerm rowWeight S.val ^ (0.234 : ℝ)) := by
  simpa only [weight, countTerm, excess, S.property.2.1] using
    contour_rate n _ _ (ring_multiplicity (torusGraph L L) S.val torus_degree_four)

/-- The three input estimates need only hold after summation over
all perimeter and excess classes. -/
theorem sizeEstimate_of_counts (ha : AreaCount) (ht : TurnCount) (hr : RowCount) :
    SizeEstimate := by
  obtain ⟨A, H, hA, hH, hea⟩ := ha
  obtain ⟨B, I, hB, hI, het⟩ := ht
  obtain ⟨C, J, hC, hJ, her⟩ := hr
  let D := max A (max B C)
  let K := max H (max I J)
  have hAD : A ≤ D := le_max_left _ _
  have hHK : H ≤ K := le_max_left _ _
  refine ⟨D, K, hA.trans_le hAD, hH.trans hHK, ?_⟩
  intro m _ _ _ hm v n
  let a (S : RootedTorusSupport v n) := countTerm (fun i _ _ ↦ areaWeight i) S.val
  let b (S : RootedTorusSupport v n) := countTerm turnWeight S.val
  let c (S : RootedTorusSupport v n) := countTerm rowWeight S.val
  have hsum := interpolate_sum a b c (M := countScale D K m n)
    (by intro S; unfold a countTerm areaWeight; positivity)
    (by intro S; unfold b countTerm turnWeight; positivity)
    (by intro S; unfold c countTerm rowWeight; positivity)
    ((hea m hm v n).trans (countScale_mono hA hH hAD hHK m n))
    ((het m hm v n).trans (countScale_mono hB hI
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)) m n))
    ((her m hm v n).trans (countScale_mono hC hJ
      (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)) m n))
  refine (Finset.sum_le_sum fun S _ ↦ weighted_rate (v := v) (n := n) S).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 0.99 ^ n)).trans_eq ?_
  rw [countScale, mul_pow]
  ring

end PEPSProofs.BiasConstant
