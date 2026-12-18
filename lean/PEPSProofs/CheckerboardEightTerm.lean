import PEPSProofs.CheckerboardEightNeighborhood

/-! Combine the actual tilted integrand with a single component estimate.
The core and leaf bounds apply to the same exterior density. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardNine (Paid)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}
open CheckerboardDirect (term)

theorem term_bound (hD : 8 ≤ D) {H K : Finset V} (hHK : H ⊆ K) (y : H → Fin 2)
    (B S C : Finset V) (v : V) (i : Fin 2) (hv : v ∈ S) (hf : v ∉ H)
    (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S)
    (ht : ∀ u ∈ closedSupportNeighborhood G S \ C,
      readoutEightEarlierDegree G (closedSupportNeighborhood G S) u = 1)
    (he : readoutEightInducedEdgeCount G C + (closedSupportNeighborhood G S \ C).card =
      readoutEightInducedEdgeCount G (closedSupportNeighborhood G S))
    {M P : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P)
    (h : Paid G D H y B ∅ C
      (M * blockFee C.card (readoutEightInducedEdgeCount G C) (C ∩ K).card))
    (ha : (∫⁻ z, deletionSharpActivity 0 (history H y) B S v i z ^ (2 : ℕ)
      ∂gaussianGraphLaw G D 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal P) :
    (∫⁻ z, term H y B S v i 1 z ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal (M * (P * Real.exp (neighborhoodLog G K (closedSupportNeighborhood G S)))) := by
  have hp := paired hD hHK y B S C hSC hCW h
  have h0 : 0 ≤ M * blockFee C.card (readoutEightInducedEdgeCount G C) (C ∩ K).card :=
    mul_nonneg hM (Real.exp_pos _).le
  refine (CheckerboardNine.paired_bound (by omega) H y B S C hSC hCW v i hv hf hp).trans
    ((mul_le_mul' ha le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul h0, mul_assoc M, ← ENNReal.ofReal_mul hP, mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (neighborhood_bound K _ C hCW ht he) hP) hM)

end PEPSProofs.ReadoutBorn.CheckerboardEight
