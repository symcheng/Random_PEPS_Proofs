import PEPSProofs.BiasConstantAlgorithm
import PEPSProofs.CircuitNative

/-! Circuit certificate for `bias:thm:constant`. The tolerances determine
the scan before any site entry is read. The same circuit handles zero
denominators and the positive fallback on exceptional inputs. -/

namespace PEPSProofs.Circuit

open BiasConstant TorusArithmetic
open TNLean.PEPS (TorusVertex)
open TNLean.MPS.AreaLaw.RationalContractionCost (run_bind)

variable {Ω : Type} {Γ : Set (Wire Ω)}

/-- Reuse the nonnegative estimate three times. Total division gives zero
at zero, so the fallback needs no extra comparison primitive. -/
private theorem positiveCost {n : ℕ} {z : Ω → ℝ} (hz : RealCost Γ n z)
    (hn : ∀ x, 0 ≤ z x) : RealCost Γ (n + 3) (fun x ↦ positiveOutput (z x)) := by
  have heq (x : Ω) : positiveOutput (z x) = z x + (1 - z x / z x) := by
    rcases (hn x).eq_or_lt with h | h
    · simp [positiveOutput, ← h]
    · simp [positiveOutput, h, div_self h.ne']
  have read : RealCost (Γ ∪ {fun x ↦ (z x : ℂ)}) 0 z :=
    wire (Or.inr (Set.mem_singleton _))
  simp only [RealCost, heq, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div]
  exact hz.seq (read.add ((Builds.const 1).sub (read.div read)))

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- Each inactive site can be padded with ones at no arithmetic cost. -/
private theorem filled [Fact (2 < L)] (A : Ω → SquareTorusRows L 2 2)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) (U : Finset (TorusVertex L L)) :
    RealCost Γ (torusActivityCount L 2 2)
      (fun x ↦ (2 : ℝ) ^ (2 * (L * L)) * productF (A x) U) := by
  simp_rw [← partial_fillRows]
  refine activity (fun x ↦ fillRows (A x) U) ?_ Finset.univ
  intro v s i
  by_cases hv : v ∈ U
  · simp only [fillRows, ite_eq_left hv]
    exact hA v s i
  · simp only [fillRows, ite_eq_right hv]
    exact Builds.const 1

private theorem biasBall (A : Ω → SquareTorusRows L 2 2)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) :
    RealCost Γ (torusActivityCount (2 * r + 3) 2 2)
      (fun x ↦ (2 : ℝ) ^ (2 * ((2 * r + 3) * (2 * r + 3))) * productF (A x) U) := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  let target : TorusVertex (2 * r + 3) (2 * r + 3) := (0, 0)
  let iso := guardedTorusSupportIso hL root target U hU
  simp_rw [fun x ↦ productF_transport iso (A x) (by decide)]
  exact filled (fun x ↦ iso.transportRows (A x)) (transport iso A hA) _

/-- The two sweeps carry the same nonzero scale, including when the
denominator of the insertion ratio vanishes. -/
private theorem biasRatio (A : Ω → SquareTorusRows L 2 2)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (i : Fin (L * L)) :
    RealCost Γ (2 * torusActivityCount (2 * r + 3) 2 2 + 1)
      (fun x ↦ insertion (productF (A x)) ((rowMajorIndex L).symm i) (localRowMajorPrefix i r)) := by
  let v := (rowMajorIndex L).symm i
  let U := localRowMajorPrefix i r
  have hnum := biasBall A hA hL v (insert v U) (local_support_with_root i r)
  have hden := biasBall A hA hL v U Finset.inter_subset_right
  have hk : (2 : ℝ) ^ (2 * ((2 * r + 3) * (2 * r + 3))) ≠ 0 := by positivity
  rw [two_mul]
  simpa only [insertion, mul_div_mul_left _ _ hk] using real_div hnum hden

variable [Fact (2 < L)]

private theorem biasNonneg (A : SquareTorusRows L 2 2) (r : ℕ) :
    0 ≤ estimate (productF A) (32 ^ (L * L)) r := by
  have h (U : Finset (TorusVertex L L)) : 0 ≤ productF A U := by
    have hn := partialContraction_nonneg (fillRows A U) Finset.univ
    rw [partial_fillRows] at hn
    exact nonneg_of_mul_nonneg_right hn (by positivity)
  unfold estimate
  split
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ div_nonneg (h _) (h _))
  · exact mul_nonneg (by positivity) (h _)

/-- Since powers of fixed constants are free wires, two operations from
the scale budget can be reserved for the positive fallback. -/
private theorem biasEstimate (A : Ω → SquareTorusRows L 2 2)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) (r : ℕ) :
    RealCost Γ (estimateCount L r - 2) (fun x ↦ estimate (productF (A x)) (32 ^ (L * L)) r) := by
  have hside : 2 < L := Fact.out
  have hN : 2 ≤ L * L := hside.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos L))
  by_cases hs : useLocalPrefix L r = true
  · have hL : 2 * r + 3 ≤ L := by
      simp only [useLocalPrefix, decide_eq_true_eq] at hs
      omega
    let k := 2 * torusActivityCount (2 * r + 3) 2 2 + 2
    let ratio (i : Fin (L * L)) (x : Ω) :=
      insertion (productF (A x)) ((rowMajorIndex L).symm i) (localRowMajorPrefix i r)
    have hprod := prod (Γ := Γ) (n := k) (fun i x ↦ (ratio i x : ℂ))
      (fun i ↦ (biasRatio A hA hL i).bound (Nat.le_succ _))
    rw [Fintype.card_fin, Nat.mul_add (L * L) k, Nat.mul_one] at hprod
    have hreal : RealCost Γ (L * L * k + L * L) (fun x ↦ ∏ i, ratio i x) := by
      simpa only [RealCost, Complex.ofReal_prod] using hprod
    have scale : RealCost Γ 0 (fun _ ↦ (32 : ℝ) ^ (L * L)) := Builds.const _
    simp only [estimate, estimateCount, ite_eq_left hs]
    exact (real_mul scale hreal).bound (by unfold k; omega)
  · have scale : RealCost Γ 0 (fun _ ↦ (8 : ℝ) ^ (L * L)) := Builds.const _
    have hscale (z : ℝ) : (8 : ℝ) ^ (L * L) * (2 ^ (2 * (L * L)) * z) = 32 ^ (L * L) * z := by
      rw [← mul_assoc, pow_mul (2 : ℝ) 2, ← mul_pow]
      norm_num
    have h := real_mul scale (filled A hA Finset.univ)
    simp only [hscale] at h
    simp only [estimate, estimateCount, ite_eq_right hs]
    exact h.bound (by omega)

/-- For fixed tolerances the radius scan and its count are independent of
the input tensors. The original writer counter pays for a single circuit
on the labelled entries, for the local and full contraction branches. -/
theorem bias (C : ℕ) (ε η : ℝ) :
    RealEval (nativeRows (L := L) (D := 2) (p := 2)) (BiasConstant.algorithm C ε η) := by
  let s := (scanRadius (L * L) C ε η L L).run
  refine ⟨s.2.toAdd + (estimateCount L s.1 + 1), ?_, ?_⟩
  · intro A
    simp only [algorithm, run_bind, run_countedEstimate, WriterT.run_mk]
    rfl
  · have hA := biasEstimate (Γ := nativeRows) (fun A : NativeTorusRows L 2 2 ↦ nativeRowsToSquare A)
      (fun v t i ↦ wire ⟨v, t, nativeTorusSiteIndexEquiv v i, rfl⟩) s.1
    simp only [algorithm, run_bind, run_countedEstimate, WriterT.run_mk]
    refine (positiveCost hA (fun A ↦ biasNonneg (nativeRowsToSquare A) s.1)).bound ?_
    have hN : 0 < L * L := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
    dsimp only [estimateCount]
    omega

end PEPSProofs.Circuit
