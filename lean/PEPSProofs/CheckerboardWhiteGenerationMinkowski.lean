import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators

/-! The finite weighted triangle inequality used to collect the matrix
continuation and the separate scalar exits of one white generation. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

universe u v

/-- Minkowski for a finite family of real columns with a common nonnegative
weight on each row. -/
theorem sqrt_sum_weighted_sum_sq_le {I J : Type*} [Fintype I] (s : Finset J)
    (w : I → ℝ) (f : I → J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Real.sqrt (∑ i, w i * (∑ j ∈ s, f i j) ^ 2) ≤
      ∑ j ∈ s, Real.sqrt (∑ i, w i * (f i j) ^ 2) := by
  let column (g : I → ℝ) : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i => Real.sqrt (w i) * g i)
  have hnorm (g : I → ℝ) : ‖column g‖ = Real.sqrt (∑ i, w i * (g i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (column g)), EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (Real.sqrt (w i) * g i) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hsum : column (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, column (fun i => f i j) := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_sum]
    funext i
    simp [column, Finset.sum_apply, Finset.mul_sum]
  simpa only [hnorm, ← hsum] using (norm_sum_le s (fun j => column (fun i => f i j)))

/-- Collect the matrix column and one column for each later scalar exit,
with the local matrix continuation weight included in every column. -/
theorem sqrt_sum_weighted_sqrt_add_sq_le {I J : Type*} [Fintype I] [Fintype J]
    (w M : I → ℝ) (S : I → J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hM : ∀ i, 0 ≤ M i) (hS : ∀ i j, 0 ≤ S i j) :
    Real.sqrt (∑ i, w i * (Real.sqrt (M i) + ∑ j, Real.sqrt (S i j)) ^ 2) ≤
      Real.sqrt (∑ i, w i * M i) + ∑ j, Real.sqrt (∑ i, w i * S i j) := by
  let column (i : I) (j : Option J) : ℝ := j.elim (Real.sqrt (M i)) (fun k => Real.sqrt (S i k))
  simpa [column, Fintype.sum_option, Real.sq_sqrt, hM, hS] using
    sqrt_sum_weighted_sum_sq_le Finset.univ w column hw

/-- States are indexed by the number of black arms left to remove. Each
parent has its own finite set of matrix-continuation choices. Its scalar
mass is the sum of the costs of exits at that parent. -/
structure BlackArmTree (State : ℕ → Type u) where
  Choice (n : ℕ) (x : State (n + 1)) : Type v
  choiceFintype (n : ℕ) (x : State (n + 1)) : Fintype (Choice n x)
  next (n : ℕ) (x : State (n + 1)) : Choice n x → State n
  weight (n : ℕ) (x : State (n + 1)) : Choice n x → ℝ
  weight_nonneg (n : ℕ) (x : State (n + 1)) (a : Choice n x) : 0 ≤ weight n x a
  scalar (n : ℕ) : State (n + 1) → ℝ
  scalar_nonneg (n : ℕ) (x : State (n + 1)) : 0 ≤ scalar n x
  terminal : State 0 → ℝ
  terminal_nonneg (x : State 0) : 0 ≤ terminal x

namespace BlackArmTree

variable {State : ℕ → Type u} (r : BlackArmTree.{u, v} State)

instance (n : ℕ) (x : State (n + 1)) : Fintype (r.Choice n x) := r.choiceFintype n x

/-- Pull a child cost back through one black arm's matrix continuation. -/
noncomputable def pullback (n : ℕ) (x : State (n + 1)) (f : State n → ℝ) : ℝ :=
  ∑ a, r.weight n x a * f (r.next n x a)

theorem pullback_mono (n : ℕ) (x : State (n + 1)) {f g : State n → ℝ}
    (h : ∀ y, f y ≤ g y) : r.pullback n x f ≤ r.pullback n x g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (r.weight_nonneg n x a)

theorem pullback_nonneg (n : ℕ) (x : State (n + 1)) {f : State n → ℝ}
    (h : ∀ y, 0 ≤ f y) : 0 ≤ r.pullback n x f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (r.weight_nonneg n x a) (h _)

/-- The terminal matrix mass, with one continuation weight per preceding arm. -/
noncomputable def matrixMass : (n : ℕ) → State n → ℝ
  | 0, x => r.terminal x
  | n + 1, x => r.pullback n x (matrixMass n)

/-- The scalar exit mass at removal `l`, starting at zero. Only matrix
continuation weights before the exit multiply the local scalar mass. -/
noncomputable def scalarMass : (n : ℕ) → State n → Fin n → ℝ
  | 0, _, l => Fin.elim0 l
  | n + 1, x, l => Fin.cases (r.scalar n x)
      (fun k => r.pullback n x (fun y => scalarMass n y k)) l

theorem matrixMass_nonneg : ∀ n x, 0 ≤ r.matrixMass n x
  | 0, x => r.terminal_nonneg x
  | n + 1, x => r.pullback_nonneg n x (matrixMass_nonneg n)

theorem scalarMass_nonneg : ∀ n x l, 0 ≤ r.scalarMass n x l
  | 0, _, l => Fin.elim0 l
  | n + 1, x, l => by
    refine Fin.cases ?_ (fun k => ?_) l
    · simpa only [scalarMass, Fin.cases_zero] using r.scalar_nonneg n x
    · simpa only [scalarMass, Fin.cases_succ] using
        r.pullback_nonneg n x (fun y => scalarMass_nonneg n y k)

/-- Iterating the ordinary triangle bound across the black arms yields one
square root for the full matrix continuation and one for each scalar exit. -/
theorem cost_le_nested_minkowski (cost : (n : ℕ) → State n → ℝ)
    (hterminal : ∀ x, cost 0 x ≤ r.terminal x)
    (hstep : ∀ n x, cost (n + 1) x ≤
      (Real.sqrt (r.pullback n x (cost n)) + Real.sqrt (r.scalar n x)) ^ 2) :
    ∀ n x, cost n x ≤ (Real.sqrt (r.matrixMass n x) + ∑ l, Real.sqrt (r.scalarMass n x l)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro x
    simpa [matrixMass, Real.sq_sqrt (r.terminal_nonneg x)] using hterminal x
  | succ n ih =>
    intro x
    have hmatrix := Real.sqrt_le_sqrt (r.pullback_mono n x ih)
    have hpull := sqrt_sum_weighted_sqrt_add_sq_le (r.weight n x)
      (fun a => r.matrixMass n (r.next n x a))
      (fun a l => r.scalarMass n (r.next n x a) l) (r.weight_nonneg n x)
      (fun a => r.matrixMass_nonneg n (r.next n x a))
      (fun a l => r.scalarMass_nonneg n (r.next n x a) l)
    have htotal := add_le_add_right (hmatrix.trans hpull) (Real.sqrt (r.scalar n x))
    refine (hstep n x).trans ((sq_le_sq₀ ?_ ?_).2 ?_)
    · exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    · simpa [matrixMass, scalarMass, pullback, Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm]
        using htotal

/-- A prefix records `removed` matrix choices and leaves `remaining` arms. -/
def Prefix (remaining : ℕ) : (removed : ℕ) → State (remaining + removed) → Type v
  | 0, _ => PUnit
  | removed + 1, x => Σ a : r.Choice (remaining + removed) x,
      Prefix remaining removed (r.next (remaining + removed) x a)

@[instance_reducible] private def prefixFintype (remaining : ℕ) :
    (removed : ℕ) → (x : State (remaining + removed)) → Fintype (r.Prefix remaining removed x)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | removed + 1, x => by
    letI (a : r.Choice (remaining + removed) x) :=
      prefixFintype remaining removed (r.next (remaining + removed) x a)
    exact inferInstanceAs (Fintype (Σ a : r.Choice (remaining + removed) x,
      r.Prefix remaining removed (r.next (remaining + removed) x a)))

instance (remaining removed : ℕ) (x : State (remaining + removed)) :
    Fintype (r.Prefix remaining removed x) := r.prefixFintype remaining removed x

/-- The state reached at the end of a matrix prefix. -/
def prefixEndpoint (remaining : ℕ) : (removed : ℕ) → (x : State (remaining + removed)) →
    r.Prefix remaining removed x → State remaining
  | 0, x, _ => x
  | removed + 1, x, p => prefixEndpoint remaining removed
      (r.next (remaining + removed) x p.1) p.2

/-- The product of the local matrix weights along a prefix. -/
noncomputable def prefixWeight (remaining : ℕ) : (removed : ℕ) → (x : State (remaining + removed)) →
    r.Prefix remaining removed x → ℝ
  | 0, _, _ => 1
  | removed + 1, x, p => r.weight (remaining + removed) x p.1 *
      prefixWeight remaining removed (r.next (remaining + removed) x p.1) p.2

/-- Sum an endpoint cost over prefixes with their product weights. -/
noncomputable def prefixMass (remaining removed : ℕ) (x : State (remaining + removed))
    (f : State remaining → ℝ) : ℝ :=
  ∑ p, r.prefixWeight remaining removed x p * f (r.prefixEndpoint remaining removed x p)

@[simp] theorem prefixMass_zero (remaining : ℕ) (x : State remaining) (f : State remaining → ℝ) :
    r.prefixMass remaining 0 x f = f x := by
  change (∑ _ : PUnit, (1 : ℝ) * f x) = f x
  simp

theorem prefixMass_succ (remaining removed : ℕ) (x : State (remaining + removed + 1))
    (f : State remaining → ℝ) : r.prefixMass remaining (removed + 1) x f =
      r.pullback (remaining + removed) x (fun y => r.prefixMass remaining removed y f) := by
  let W (a : r.Choice (remaining + removed) x)
      (q : r.Prefix remaining removed (r.next (remaining + removed) x a)) : ℝ :=
    r.prefixWeight remaining removed (r.next (remaining + removed) x a) q *
      f (r.prefixEndpoint remaining removed (r.next (remaining + removed) x a) q)
  change (∑ p : Σ a : r.Choice (remaining + removed) x,
      r.Prefix remaining removed (r.next (remaining + removed) x a),
      r.weight (remaining + removed) x p.1 * _ * _) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ q, (r.weight (remaining + removed) x a * _) * _) =
    r.weight (remaining + removed) x a * ∑ q, W a q
  simp only [Finset.mul_sum, W, prefixEndpoint, mul_assoc]

/-- The complete matrix coefficient sums over full prefixes, weighting each
terminal mass by the product of all earlier local continuation weights. -/
theorem matrixMass_eq_prefixMass : ∀ (removed : ℕ) (x : State (0 + removed)),
    r.matrixMass (0 + removed) x = r.prefixMass 0 removed x r.terminal
  | 0, x => by simp [matrixMass]
  | removed + 1, x => by
    rw [prefixMass_succ]
    change r.pullback (0 + removed) x (r.matrixMass (0 + removed)) = _
    congr 1
    funext y
    exact matrixMass_eq_prefixMass removed y

/-- The scalar coefficient at removal `removed` sums the scalar costs at
all prefixes of exactly that length. -/
theorem scalarMass_eq_prefixMass (remaining : ℕ) :
    ∀ (removed : ℕ) (x : State (remaining + 1 + removed)),
      r.scalarMass (remaining + 1 + removed) x ⟨removed, by omega⟩ =
        r.prefixMass (remaining + 1) removed x (r.scalar remaining)
  | 0, x => by simp [scalarMass]
  | removed + 1, x => by
    let l : Fin (remaining + 1 + removed) := ⟨removed, by omega⟩
    rw [prefixMass_succ]
    change r.pullback (remaining + 1 + removed) x
      (fun y => r.scalarMass (remaining + 1 + removed) y l) = _
    congr 1
    funext y
    exact scalarMass_eq_prefixMass remaining removed y

#print axioms sqrt_sum_weighted_sum_sq_le
#print axioms sqrt_sum_weighted_sqrt_add_sq_le
#print axioms cost_le_nested_minkowski
#print axioms matrixMass_eq_prefixMass
#print axioms scalarMass_eq_prefixMass

end BlackArmTree

end PEPSProofs.CheckerboardWhiteGeneration
