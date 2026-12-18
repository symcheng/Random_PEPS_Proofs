import PEPSProofs.CircuitActivity
import PEPSProofs.CircuitCertificate
import PEPSProofs.CircuitTransport
import PEPSProofs.TorusPrefixTheorem

/-! Arithmetic circuits for the actual guard-box ratios, including the
full-contraction branch. The radius is fixed before the tensor draw. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs

open TorusArithmetic

namespace Circuit

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] {Ω : Type} {Γ : Set (Wire Ω)}

private theorem guardBox (A : Ω → SquareTorusRows L D p)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) (hD : D ≠ 0)
    {r : ℕ} (hL : 2 * r + 3 ≤ L) (root : TorusVertex L L)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) :
    RealCost Γ (torusActivityCount (2 * r + 3) D p) (fun x ↦ partialContraction (A x) U) := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  let target : TorusVertex (2 * r + 3) (2 * r + 3) := (0, 0)
  let iso := guardedTorusSupportIso hL root target U hU
  let S := torusOffsetSupport target (torusSupportOffsets root r U)
  have h := activity (fun x ↦ iso.transportRows (A x)) (transport iso A hA) S
  simp_rw [fun x ↦ partialContraction_eq_guarded_torus hL hD root target (A x) U hU]
  exact h

private theorem localRatio (A : Ω → SquareTorusRows L D p)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) (hD : D ≠ 0)
    {r : ℕ} (hr : 0 < r) (hs : useLocalPrefix L r = true) (i : Fin (L * L)) :
    RealCost Γ (2 * torusActivityCount (2 * r + 3) D p + 1)
      (fun x ↦ torusLocalRatio (A x) i r) := by
  let v := (rowMajorIndex L).symm i
  let U := localRowMajorPrefix i r
  have hL := guarded_side_le hr hs
  have hnum := guardBox A hA hD hL v (insert v U) (local_support_with_root i r)
  have hden := guardBox A hA hD hL v U (fun _ h ↦ (Finset.mem_inter.mp h).2)
  rw [two_mul]
  exact real_div hnum hden

variable [Fact (2 < L)]

/-- The count carried by the writer pays for a circuit on the original
entries. Access through an index permutation is allowed for labelled tori. -/
theorem prefixCircuit (A : Ω → SquareTorusRows L D p)
    (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i)) (hD : D ≠ 0) {r : ℕ} (hr : 0 < r) :
    RealEval Γ (fun x ↦ torusPrefixArithmetic (A x) hr) := by
  let k := 2 * torusActivityCount (2 * r + 3) D p + 1
  refine ⟨torusEstimateCount L D p r k, ?_, ?_⟩
  · intro x
    rw [run_torusPrefixArithmetic _ hD]
    rfl
  · simp only [run_torusPrefixArithmetic _ hD]
    have scale : RealCost Γ 0 (fun _ ↦ torusWeightScale L D p) :=
      Builds.const (torusWeightScale L D p)
    by_cases hs : useLocalPrefix L r = true
    · have hprod := prod (Γ := Γ) (n := k)
        (fun (i : Fin (L * L)) x ↦ (torusLocalRatio (A x) i r : ℂ))
        (fun i ↦ localRatio A hA hD hr hs i)
      rw [Fintype.card_fin] at hprod
      have hreal : RealCost Γ (L * L * (k + 1))
          (fun x ↦ ∏ i : Fin (L * L), torusLocalRatio (A x) i r) := by
        simpa only [RealCost, Complex.ofReal_prod] using hprod
      simp only [torusPrefixEstimate, torusEstimateCount, hs, ite_true]
      exact (real_mul scale hreal).bound (by rw [Nat.mul_add, Nat.mul_one]; omega)
    · have hall := activity A hA Finset.univ
      simp only [torusPrefixEstimate, torusEstimateCount, hs, Bool.false_eq_true, ite_false,
        torusFullWeight]
      exact (real_mul scale hall).bound (by
        unfold rectangularActivityCount torusActivityCount
        omega)

/-- A norm witness must use a single positive radius for all inputs
and admit a circuit whose budget is its reported counter. -/
def NormEval (E : SquareTorusRows L D p → Arithmetic ℝ) : Prop :=
  (∃ (r : ℕ) (hr : 0 < r), E = fun T ↦ torusPrefixArithmetic T hr) ∧ RealEval rows E

theorem normEval (hD : D ≠ 0) {r : ℕ} (hr : 0 < r) :
    NormEval (fun T : SquareTorusRows L D p ↦ torusPrefixArithmetic T hr) := by
  exact ⟨⟨r, hr, rfl⟩, prefixCircuit id input hD hr⟩

end Circuit

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Accuracy with probability at least `1-η` and the original polynomial cost
scaling at fixed `p`, `D`, `C`, and `β`. Inputs are the entries of the actual
Gaussian PEPS. The only statistical hypothesis is actual-prefix locality. -/
theorem thmA_regular_torus (hD : 2 ≤ D) (hp : 2 ≤ p) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (hlocality : TorusActualPrefixLocality L D p C β) :
    let N := L * L
    let K := ((p : ℝ) / (p - 1)) * C
    let exponent := 64 * Real.log D / β
    ∃ evaluate : SquareTorusRows L D p → Arithmetic ℝ,
      Circuit.NormEval evaluate ∧
      (∀ A, ((evaluate A).run.2.toAdd : ℝ) ≤
        ((6 * p + 27) * (D : ℝ) ^ 64 * prefixRadiusFactor K β ^ exponent) *
          N * ((N : ℝ) / (ε * η)) ^ exponent) ∧
      (gaussianGraphLaw (torusGraph L L) D p).real {x |
        |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)| >
          ε * graphSquaredNorm (gaussianGraphRows x)} ≤ η := by
  let K := ((p : ℝ) / (p - 1)) * C
  let r := prefixRadius (L * L) K β ε η
  have hpr : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hD' : D ≠ 0 := by omega
  have hp' : p ≠ 0 := by omega
  have hr : 0 < r := prefixRadius_pos (L * L) K β ε η
  let evaluate (A : SquareTorusRows L D p) := torusPrefixArithmetic A hr
  have hrun (A : SquareTorusRows L D p) := run_torusPrefixArithmetic A hD' hr
  refine ⟨evaluate, Circuit.normEval hD' hr, ?_, ?_⟩
  · intro A
    rw [show (evaluate A).run = _ from hrun A]
    exact torusEstimateCount_polynomial (NeZero.pos L) hD (show 0 < K by dsimp [K]; positivity)
      hβ hε hε1.le hη hη1.le
  · have hacc := torus_gaussian_prefix_accuracy (by omega : 0 < D) (by omega : 1 < p)
      hC hβ hε hη hlocality
    simp only [← torusFullWeight_eq_graphSquaredNorm _ hp' hD',
      show ∀ A, (evaluate A).run.1 = torusPrefixEstimate A r from fun A ↦ congrArg Prod.fst (hrun A)]
    exact hacc

end PEPSProofs
