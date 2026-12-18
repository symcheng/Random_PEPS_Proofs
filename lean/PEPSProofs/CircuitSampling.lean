import PEPSProofs.BornSparseSamplingBudget
import PEPSProofs.CircuitVector

/-! Arithmetic on the realized branch of a sequential sampler.
The trace is defined without a writer. It prices every comparison and
every subtraction, including failure to select a bin at the endpoint. -/

open MeasureTheory
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)

noncomputable section

namespace PEPSProofs.Circuit

open ReadoutBorn

/-- A successful comparison costs one. Passing a bin costs the comparison
and the subtraction that updates the uniform input. -/
def scan : (p : ℕ) → (Fin p → ℝ) → ℝ → Option (Fin p) × ℕ
  | 0, _, _ => (none, 0)
  | p + 1, w, u =>
    if u < w 0 then (some 0, 1)
    else
      let tail := scan p (w ∘ Fin.succ) (u - w 0)
      (tail.1.map Fin.succ, 2 + tail.2)

private theorem search_eq (p : ℕ) (w : Fin p → ℝ) (u : ℝ) :
    (countedCategoricalSearch p w u).run =
      ((scan p w u).1, Multiplicative.ofAdd (scan p w u).2) := by
  induction p generalizing u with
  | zero => rfl
  | succ p ih =>
    by_cases hu : u < w 0
    · simp only [countedCategoricalSearch, scan, ite_eq_left hu, WriterT.run_mk]
    · simp only [countedCategoricalSearch, scan, ite_eq_right hu, run_bind, run_pure,
        WriterT.run_mk, ih]
      exact Prod.ext rfl (congrArg Multiplicative.ofAdd (congrArg (2 + ·) (Nat.add_zero _)))

variable {p m : ℕ} [NeZero p]

theorem draw_eq (w : Fin p → ℝ) (u : unitInterval) :
    (countedCategorical w u).run =
      ((scan p w u).1.getD 0, Multiplicative.ofAdd (scan p w u).2) := by
  simp only [countedCategorical, run_bind, run_pure, search_eq]
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd (Nat.add_zero _))

/-- A history chooses the vector computation for the next draw.
No future outcome or unused uniform input is available to that computation. -/
abbrev Kernel (p : ℕ) :=
  ∀ t : ℕ, (Fin t → Fin p) → Arithmetic (Vector ℝ p)

/-- Exact outcomes and cost for one sequence of uniforms. -/
def branch (K : Kernel p) :
    (n : ℕ) → (Fin n → unitInterval) → (Fin n → Fin p) × ℕ
  | 0, _ => (Fin.elim0, 0)
  | n + 1, u =>
    let past := branch K n (Fin.init u)
    let w := (K n past.1).run
    let pick := scan p (fun a : Fin p ↦ w.1[a.val]) (u (Fin.last n))
    (Fin.snoc past.1 (pick.1.getD 0), past.2 + (w.2.toAdd + pick.2))

theorem branch_eq (K : Kernel p) (n : ℕ) (u : Fin n → unitInterval) :
    (countedCategoricalTranscript K n u).run =
      ((branch K n u).1, Multiplicative.ofAdd (branch K n u).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countedCategoricalTranscript, branch, run_bind, run_pure, ih, draw_eq]
    rfl

variable {Ω R : Type} {Γ : Set (Wire Ω)} {post : (Fin m → Fin p) → R}
  {E : Ω → (Fin m → unitInterval) → Arithmetic R}

/-- A sampler pays for preprocessing and each entire vector used by its
actual comparison path. The result and reported counter agree for *every*
tensor and every seed. The only final processing is the specified discrete
map, e.g. truncating a transcript according to the given stopping rule. -/
def SamplingEval (Γ : Set (Wire Ω)) (post : (Fin m → Fin p) → R)
    (E : Ω → (Fin m → unitInterval) → Arithmetic R) : Prop :=
  ∃ (k : ℕ) (Δ : Set (Wire Ω)) (K : Ω → Kernel p),
    Builds Γ k Δ ∧
    (∀ t < m, ∀ h, VectorEval (Γ ∪ Δ) (fun x ↦ K x t h)) ∧
    ∀ x u, (E x u).run =
      (post (branch (K x) m u).1, Multiplicative.ofAdd (k + (branch (K x) m u).2))

theorem SamplingEval.of_prepared {k : ℕ} {Δ : Set (Wire Ω)} (K : Ω → Kernel p)
    (hpre : Builds Γ k Δ)
    (hK : ∀ t < m, ∀ h, VectorEval (Γ ∪ Δ) (fun x ↦ K x t h))
    (hrun : ∀ x u, (E x u).run =
      (post (countedCategoricalTranscript (K x) m u).run.1,
        Multiplicative.ofAdd k * (countedCategoricalTranscript (K x) m u).run.2)) :
    SamplingEval Γ post E := by
  refine ⟨k, Δ, K, hpre, hK, ?_⟩
  intro x u
  rw [hrun, branch_eq]
  rfl

theorem SamplingEval.of_kernel (K : Ω → Kernel p)
    (hK : ∀ t < m, ∀ h, VectorEval Γ (fun x ↦ K x t h))
    (hrun : ∀ x u, (E x u).run =
      (post (countedCategoricalTranscript (K x) m u).run.1,
        (countedCategoricalTranscript (K x) m u).run.2)) :
    SamplingEval Γ post E := by
  apply SamplingEval.of_prepared K (Builds.read (Set.empty_subset Γ))
  · simpa only [Set.union_empty] using hK
  · intro x u
    rw [hrun, show Multiplicative.ofAdd (0 : ℕ) = 1 from rfl, one_mul]

/-- A nonempty list of categories always incurs a comparison. -/
theorem scan_pos (w : Fin p → ℝ) (u : ℝ) : 0 < (scan p w u).2 := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    rw [scan]
    split
    · exact Nat.one_pos
    · exact Nat.add_pos_left (by decide) _

theorem branch_min (K : Kernel p) (n : ℕ) (u : Fin n → unitInterval) :
    n ≤ (branch K n u).2 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [branch]
    exact Nat.add_le_add (ih (Fin.init u))
      ((scan_pos _ _).trans_le (Nat.le_add_left _ _))

/-- A reported zero cost is impossible for even one draw. This also
covers the dummy draws after an adaptive protocol has stopped. -/
theorem SamplingEval.minimum (he : SamplingEval Γ post E) (x : Ω)
    (u : Fin m → unitInterval) : m ≤ (E x u).run.2.toAdd := by
  obtain ⟨k, _, K, _, _, hrun⟩ := he
  rw [hrun]
  exact (branch_min (K x) m u).trans (Nat.le_add_left _ k)

end PEPSProofs.Circuit
