import PEPSProofs.CheckerboardEightLeafStep
import PEPSProofs.CheckerboardNineReduction

/-! Use the true history in both integrals. Charge the premium on a superset
of that history so the final expression depends only on the color of the leaves. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardNine (inversePair Paid Paired)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

theorem leaf_pair (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2)
    (B S C : Finset V) (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S) :
    let W := closedSupportNeighborhood G S
    let E := bornSupportExteriorDensity (G := G) (D := D) H y S
    inversePair E H y B (Finset.univ \ C) (Finset.univ \ W) 2 ≤
      ENNReal.ofReal (leafFee (W \ C).card ((W \ C) ∩ H).card) ^ (2 : ℕ) := by
  intro W E
  have hu := leaf_integral hD H y ∅ (fun _ ↦ 0) Finset.univ S C hSC hCW
  simp only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one] at hu
  refine (mul_le_mul' (leaf_integral hD H y H y B S C hSC hCW) hu).trans_eq ?_
  obtain ⟨hk, ho, _⟩ := leaf_constants
  unfold leafFee
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (zero_le_one.trans hk),
    ENNReal.ofReal_pow (zero_le_one.trans ho), mul_pow, ← pow_mul, Nat.mul_comm 2,
    pow_mul, mul_right_comm]
  simp only [W, sq]

theorem leaf_mono {t m n : ℕ} (h : m ≤ n) : leafFee t m ≤ leafFee t n := by
  unfold leafFee
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ leaf_constants.2.1 h)
    (pow_nonneg (zero_le_one.trans leaf_constants.1) _)

theorem paired (hD : 8 ≤ D) {H K : Finset V} (hHK : H ⊆ K) (y : H → Fin 2)
    (B S C : Finset V) (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S)
    {k : ℝ} (h : Paid G D H y B ∅ C k) :
    let T := closedSupportNeighborhood G S \ C
    Paired G D H y B S C (ENNReal.ofReal k) (ENNReal.ofReal (leafFee T.card (T ∩ K).card)) := by
  intro T
  refine ⟨CheckerboardNine.core_pair hD H y B S C hCW h, ?_⟩
  have hm : (T ∩ H).card ≤ (T ∩ K).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hHK)
  exact (leaf_pair hD H y B S C hSC hCW).trans
    (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (leaf_mono hm)) _)

end PEPSProofs.ReadoutBorn.CheckerboardEight
