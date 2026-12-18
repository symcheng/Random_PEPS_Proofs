import PEPSProofs.CheckerboardNineLeaves
import PEPSProofs.CheckerboardNineTorusTail
import PEPSProofs.CheckerboardDirectStep
import PEPSProofs.CheckerboardJointSampling

/-! From the core fourth moments to the fixed and adaptive Born guarantees. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open TNLean.PEPS (TorusVertex torusGraph)
open CheckerboardDirect (moment term_eq step_of_moments)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def coreFee (c p u : ℕ) : ℝ := orderFee c p u 0 0

theorem fee_split (c p u t m : ℕ) :
    coreFee c p u * leafFee t m = orderFee c p u t m := by
  have h : leafPremium = 1101947 / 1000000 := by norm_num [leafPremium, leafBase, leafPrice]
  have hk : leafBase = 1191177 / 1000000 := by norm_num [leafBase, leafPrice]
  simp only [coreFee, orderFee, leafFee, h, hk, pow_zero, mul_one, mul_assoc]

/-- Only the integrated fourth moments on the core remain, for masks used by the sampler.
The marked sites for the Gaussian denominators are precisely the observed history H. -/
def InverseBound (D : ℕ) (M : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)]
    (H : Finset (TorusVertex n n)) (y : H → Fin 2) (v : TorusVertex n n) (r : ℕ),
    checkerboardUseBall n r → v ∉ H →
    (∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(torusGraph n n).Adj x z) →
    ∀ S ∈ exteriorRootComponents (torusGraph n n) (torusPrefixBall v r) v,
      let W := closedSupportNeighborhood (torusGraph n n) S
      ∃ (C : Finset (TorusVertex n n)),
        S ⊆ C ∧ C ⊆ W ∧ (∀ u ∈ W \ C, readoutEightEarlierDegree (torusGraph n n) W u = 1) ∧
        let F := leafDensity (G := torusGraph n n) (D := D) H y (torusPrefixBall v r) S C
        let a := ENNReal.ofReal (M * coreFee C.card (supportBoundaryCount (torusGraph n n) C)
          (C ∩ H).card)
        inversePair F H y (torusPrefixBall v r) Finset.univ (Finset.univ \ C) 4 ≤
          a ^ (4 : ℕ) * (∫⁻ z, F z ∂gaussianGraphLaw (torusGraph n n) D 2) ^ (2 : ℕ)

theorem component (hD : 9 ≤ D) {M : ℝ} (hm : 0 < M) (hi : InverseBound D M)
    (H : Finset TV) (y : H → Fin 2) (v : TV) (r : ℕ) (hr : checkerboardUseBall L r)
    (hf : v ∉ H) (hK : ∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(Γ).Adj x z)
    (S : Finset TV) (hS : S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v) :
    moment D H y v r 0 1 S ≤ ENNReal.ofReal (M * shapeCharge S) := by
  obtain ⟨hv, _, _⟩ := (mem_exteriorRootComponents _ _ _ _).mp hS
  obtain ⟨C, hSC, hCW, ht, hcore⟩ := hi L H y v r hr hf hK S hS
  have hp := paired_of_core hD H y (torusPrefixBall v r) S C hSC hCW hcore
  have h0 : 0 ≤ M * coreFee C.card (supportBoundaryCount Γ C) (C ∩ H).card := by
    unfold coreFee orderFee
    positivity
  have hH : ∀ x ∈ H, ∀ z ∈ H, ¬(Γ).Adj x z := fun x hx z hz ↦
    hK x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz)
  have ha := packed_activity hD H (insert v H) y (Finset.subset_insert _ _) hK
    (torusPrefixBall v r) S v hv (Finset.mem_insert_self _ _)
    (connected_of_mem_exteriorRootComponents _ hS) (0 : Fin 2)
  have hd : D ≠ 0 := by omega
  unfold moment
  rw [← lintegral_congr_ae (term_eq (G := Γ) hd H y (torusPrefixBall v r) S v 0
    (s := 1) zero_le_one le_rfl)]
  refine (paired_bound hd H y _ S C hSC hCW v 0 hv hf hp).trans ((mul_le_mul' ha le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul h0, mul_assoc M, fee_split, ← ENNReal.ofReal_mul (packed_pos _ _ _).le, mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (order_le_charge hH hSC hCW ht) hm.le)

theorem step_of_inverse (hD : 9 ≤ D) {M : ℝ} (hm : 0 < M) (hi : InverseBound D M) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (color : Set (TorusVertex n n)),
        (∀ u ∈ color, ∀ w ∈ color, ¬(torusGraph n n).Adj u w) →
        ∀ r, checkerboardUseBall n r →
          CheckerboardBallStepBound n D 2 color r (C * Real.exp (-β) ^ r) := by
  obtain ⟨A, hA, ht⟩ := shape_tail
  refine ⟨M * A, -Real.log (995 / 1000), by positivity,
    neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), ?_⟩
  intro n _ _ _ color hc r hr
  rw [neg_neg, Real.exp_log (by norm_num)]
  refine step_of_moments (by omega) color hc r hr (s := 1) zero_lt_one le_rfl (by positivity) ?_
  intro H y v hf hK
  refine (Finset.sum_le_sum fun S hS ↦ component hD hm hi H y v r hr hf hK S hS).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ mul_nonneg hm.le (charge_pos S).le),
    ← Finset.mul_sum, mul_assoc M]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ht n v r) hm.le)

theorem joint_independent_of_inverse (hD : 9 ≤ D) {M : ℝ} (hm : 0 < M) (hi : InverseBound D M) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (color : Set (TorusVertex n n)),
        (∀ u ∈ color, ∀ w ∈ color, ¬(torusGraph n n).Adj u w) →
        CheckerboardJointGuarantee n D 2 color C β := by
  obtain ⟨C, β, hC, hβ, h⟩ := step_of_inverse hD hm hi
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ color hc
  exact checkerboard_joint_of_step (by omega) hC hβ (h n color hc)

/-- Both choices of checkerboard color, conditional on the core fourth moments. -/
theorem joint_of_inverse (hD : 9 ≤ D) {M : ℝ} (hm : 0 < M) (hi : InverseBound D M) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n D 2
          {v | checkerboardSevenBlack he phase v = true} C β := by
  obtain ⟨C, β, hC, hβ, h⟩ := joint_independent_of_inverse hD hm hi
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ he phase
  apply h
  intro u hu w hw hadj
  exact checkerboardSevenBlack_adj he phase hadj
    ((show checkerboardSevenBlack he phase u = true from hu).trans
      (show checkerboardSevenBlack he phase w = true from hw).symm)

end PEPSProofs.ReadoutBorn.CheckerboardNine
