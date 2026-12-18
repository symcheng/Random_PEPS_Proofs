import PEPSProofs.CircuitCertificate
import PEPSProofs.CircuitProjector
import PEPSProofs.FixedObservableUniformCorrelation

/-! Circuits for parts (ii) and (iii) of `ext:thm:fullobservables` and their
specialization in `fd:thm:fivefull`. The operators are fixed before sampling.
We charge for the coefficient products and materialize the two-site matrix
once, so that all projector terms can reuse its entries. -/

namespace PEPSProofs.Circuit

open TNLean.PEPS (TorusVertex)
open FrontierFive

private theorem coefficient {Ω V : Type} {Γ : Set (Wire Ω)} {p : ℕ}
    (X : Finset V) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (hO : ∀ a b, Cost Γ 0 (fun _ ↦ O a b)) (j : ProductProjectorIndex X p) :
    Cost Γ (X.card + 1) (fun _ ↦ productProjectorWeight O j) := by
  have hprod (w : X → ℂ) : Cost Γ X.card (fun _ ↦ ∏ x, w x) := by
    simpa only [Fintype.card_coe, Nat.zero_add, Nat.mul_one] using
      prod (Γ := Γ) (fun x _ ↦ w x) (fun x ↦ Builds.const (w x))
  unfold productProjectorWeight
  rw [← Nat.zero_add X.card]
  exact Builds.mul (hO j.1 j.2.1) (hprod _)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

private theorem observableOfEntries {Γ : Set (Wire (SquareTorusRows L D p))}
    (hΓ : rows ⊆ Γ) (hD : D ≠ 0) (KLog βLog : ℝ) (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (hO : ∀ a b, Cost Γ 0 (fun _ ↦ O a b))
    (ε η : ℝ) : RealEval Γ (torusObservableEstimate KLog βLog X (m := m) O ε η) := by
  let K : ℝ := outcomeCap p m
  let I := ProductProjectorIndex X p
  let r := prefixRadius (Fintype.card (TorusVertex L L)) KLog (2 * βLog) (ε / K) (η / K)
  let k := if X.Nonempty then TorusArithmetic.fixedClusterBornCount X r D p else 0
  refine ⟨Fintype.card I * (X.card + 3 + k), ?_, ?_⟩
  · intro T
    rw [torusObservableEstimate_run hD]
    rfl
  · let F : I → Wire (SquareTorusRows L D p) := fun j T ↦
      productProjectorWeight O j *
        ((torusProjectorEstimate KLog βLog X (productProjectorVectors j) (ε / K) (η / K) T).run.1 : ℂ)
    have hF (j : I) : Cost Γ (X.card + 1 + k + 1) (F j) :=
      Builds.mul (coefficient X O hO j) ((projector hD X (productProjectorVectors j) r).inputs hΓ)
    have hs := (sum F hF).re
    rw [show X.card + 1 + k + 1 + 1 = X.card + 3 + k by omega] at hs
    simp only [torusObservableEstimate_run hD, observableEstimate, ← Complex.re_sum]
    exact hs

/-- A fixed operator's projector expansion fits its reported budget. -/
theorem observable (hD : D ≠ 0) (KLog βLog : ℝ) (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (ε η : ℝ) :
    RealEval (rows (D := D)) (torusObservableEstimate KLog βLog X (m := m) O ε η) := by
  exact observableOfEntries (Set.Subset.refl _) hD KLog βLog X O
    (fun a b ↦ Builds.const (O a b)) ε η

/-- Compute the two-site product once and combine three estimates on the same input. -/
theorem correlation (hD : D ≠ 0) (KLog βLog : ℝ) (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (ε η : ℝ) :
    RealEval (rows (D := D)) (torusCorrelationEstimate KLog βLog i j hij A B ε η) := by
  let I := ({i, j} : Finset (TorusVertex L L)) → Fin p
  let C := pairProductObservable i j hij A B
  let F : I × I → Wire (SquareTorusRows L D p) := fun q _ ↦ C q.1 q.2
  have hF (q : I × I) : Cost rows 1 (F q) := by
    let x : ↥({i, j} : Finset (TorusVertex L L)) := ⟨i, Finset.mem_insert_self _ _⟩
    let y : ↥({i, j} : Finset (TorusVertex L L)) :=
      ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    exact Builds.mul (Builds.const (A (q.1 x) (q.2 x))) (Builds.const (B (q.1 y) (q.2 y)))
  have hC : Builds rows (p ^ 4) (Set.range F) := by
    have hcard : Fintype.card (I × I) = p ^ 4 := by
      simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Finset.card_pair hij]
      ring
    simpa only [hcard, Nat.mul_one] using family F hF
  have hΓ : rows ⊆ rows ∪ Set.range F := Set.subset_union_left
  obtain ⟨ka, hka, ha⟩ := observable hD KLog βLog {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3)
  obtain ⟨kb, hkb, hb⟩ := observable hD KLog βLog {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3)
  obtain ⟨kc, hkc, hc⟩ := observableOfEntries hΓ hD KLog βLog {i, j} (m := 2) C
    (fun a b ↦ wire (Or.inr ⟨(a, b), rfl⟩)) (ε / 4) (η / 3)
  refine ⟨p ^ 4 + ka + kb + kc + 2, ?_, ?_⟩
  · intro T
    rw [torusCorrelationEstimate_run, hka, hkb, hkc]
    rfl
  · simp only [torusCorrelationEstimate_run]
    exact (real_sub (hC.seq hc) (real_mul ha hb)).bound (by omega)

/-- Bond-five specialization of the observable circuit. -/
theorem fiveObservable (X : Finset (TorusVertex L L)) {m : ℕ}
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (ε η : ℝ) :
    RealEval rows (fiveObservableEstimate X (m := m) O ε η) := by
  exact observable (by decide : 5 ≠ 0) (2 * fiveFixedReadoutConstant p m) (1 / 400) X (m := m) O ε η

/-- Bond-five specialization of the connected-correlation circuit. -/
theorem fiveCorrelation (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (ε η : ℝ) :
    RealEval rows (fiveCorrelationEstimate i j hij A B ε η) := by
  exact correlation (by decide : 5 ≠ 0) (2 * fiveFixedReadoutConstant p 2) (1 / 400) i j hij A B ε η

end PEPSProofs.Circuit
