import PEPSProofs.CheckerboardNineClosed
import PEPSProofs.CheckerboardNineSingleton
import PEPSProofs.CheckerboardNineSplit
import PEPSProofs.ReadoutDeletionEightPlanTail

/-! The two leaf integrals for the actual ball, trace and history, at inverse order two. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

def leafBase : ℝ := leafPrice 0

def leafPremium : ℝ := (leafPrice 1 : ℝ) / leafBase

def leafFee (t m : ℕ) : ℝ := leafBase ^ t * leafPremium ^ m

theorem leaf_constants :
    1 ≤ leafBase ∧ 1 ≤ leafPremium ∧
    readoutGammaSecond 18 ≤ leafBase ∧ readoutGammaSecond 9 ≤ leafBase * leafPremium ^ 2 := by
  norm_num [leafPremium, leafBase, leafPrice, readoutGammaSecond]

/-- H is the history in the exterior density, K the selected rows in the ratio.
The full trace uses K = ∅ but retains H in the density. -/
theorem leaf_integral (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2)
    (K : Finset V) (a : K → Fin 2) (B S C : Finset V)
    (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S) :
    let W := closedSupportNeighborhood G S
    (∫⁻ z, bornSupportExteriorDensity H y S z *
      factor K a B (Finset.univ \ C) (Finset.univ \ W) 2 z ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal leafBase ^ (W \ C).card *
        (ENNReal.ofReal leafPremium ^ (2 : ℕ)) ^ ((W \ C) ∩ K).card := by
  intro W
  obtain ⟨hk, ho, ht, hm⟩ := leaf_constants
  have hp : ∀ v ∈ W \ C, 0 < supportDegree G C v := by
    intro v hv
    rw [CheckerboardPlan.degree_contacts]
    exact readoutEight_earlierDegree_pos_of_support_subset S C hSC hv
  have he : ∀ x z : gaussianGraphSamples G D 2, (∀ v ∉ W \ C, x v = z v) →
      bornSupportExteriorDensity H y S x = bornSupportExteriorDensity H y S z := by
    intro x z h
    exact bornSupportExteriorDensity_congr_off (by omega) (by decide) H y S x z
      fun v hv ↦ h v (fun t ↦ hv (Finset.mem_sdiff.mp t).1)
  have hb := contacts hD K a B (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
    (ENNReal.one_le_ofReal.mpr hk) (one_le_pow₀ (ENNReal.one_le_ofReal.mpr ho) (n := 2))
    (fun n hn ↦ (negative_second (by decide : 2 < 18) hn).trans
      (ENNReal.ofReal_le_ofReal (by simpa using ht)))
    (fun n hn ↦ (negative_second (by decide : 2 < 9) hn).trans (by
      rw [← ENNReal.ofReal_pow (zero_le_one.trans ho),
        ← ENNReal.ofReal_mul (zero_le_one.trans hk)]
      exact ENNReal.ofReal_le_ofReal (by simpa using hm)))
    C W hCW hp _ (bornSupportExteriorDensity_measurable H y S) he
  rw [bornSupportExteriorDensity_lintegral (by omega) (by decide), mul_one] at hb
  exact hb

theorem leaf_pair (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2)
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

/-- Once the core is integrated, the second-moment half of Paired is automatic. -/
theorem paired_of_core (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2)
    (B S C : Finset V) (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S)
    {a : ℝ≥0∞}
    (hc : let F := leafDensity (G := G) (D := D) H y B S C
          inversePair F H y B Finset.univ (Finset.univ \ C) 4 ≤
            a ^ (4 : ℕ) * (∫⁻ z, F z ∂gaussianGraphLaw G D 2) ^ (2 : ℕ)) :
    let T := closedSupportNeighborhood G S \ C
    Paired G D H y B S C a (ENNReal.ofReal (leafFee T.card (T ∩ H).card)) := by
  exact ⟨hc, leaf_pair hD H y B S C hSC hCW⟩

end PEPSProofs.ReadoutBorn.CheckerboardNine
