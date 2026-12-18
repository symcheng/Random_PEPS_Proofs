import PEPSProofs.TorusPrefixCost

/-! Straight-line arithmetic over the coordinates of the input tensor.
A wire is a function of the *whole* input. A free scalar has to be constant
over that input space. A computation materializes all wires in its output
set at once. The sequential rule makes these wires available for reuse. -/

namespace PEPSProofs.Circuit

abbrev Wire (Ω : Type) := Ω → ℂ

variable {Ω : Type}

/-- Upper bounds for simultaneous evaluation. Real projection is free.
Each binary operation, conjugation and comparison with a fixed threshold
costs one. The comparison can only select between two fixed constants. -/
inductive Builds : Set (Wire Ω) → ℕ → Set (Wire Ω) → Prop
  | read {Γ Δ} (h : Δ ⊆ Γ) : Builds Γ 0 Δ
  | const {Γ} (c : ℂ) : Builds Γ 0 {fun _ ↦ c}
  | add {Γ n m f g} : Builds Γ n {f} → Builds Γ m {g} →
      Builds Γ (n + m + 1) {fun x ↦ f x + g x}
  | sub {Γ n m f g} : Builds Γ n {f} → Builds Γ m {g} →
      Builds Γ (n + m + 1) {fun x ↦ f x - g x}
  | mul {Γ n m f g} : Builds Γ n {f} → Builds Γ m {g} →
      Builds Γ (n + m + 1) {fun x ↦ f x * g x}
  | div {Γ n m f g} : Builds Γ n {f} → Builds Γ m {g} →
      Builds Γ (n + m + 1) {fun x ↦ f x / g x}
  | conj {Γ n f} : Builds Γ n {f} →
      Builds Γ (n + 1) {fun x ↦ star (f x)}
  | re {Γ n f} : Builds Γ n {f} →
      Builds Γ n {fun x ↦ ((f x).re : ℂ)}
  | threshold {Γ n f} (t u v : ℝ) : Builds Γ n {f} →
      Builds Γ (n + 1) {fun x ↦ if t ≤ (f x).re then (u : ℂ) else (v : ℂ)}
  | both {Γ n m Δ Λ} : Builds Γ n Δ → Builds Γ m Λ →
      Builds Γ (n + m) (Δ ∪ Λ)
  | seq {Γ n m Δ Λ} : Builds Γ n Δ → Builds (Γ ∪ Δ) m Λ →
      Builds Γ (n + m) Λ
  | inputs {Γ Γ' n Δ} : Builds Γ n Δ → Γ ⊆ Γ' → Builds Γ' n Δ
  | outputs {Γ n Δ Δ'} : Builds Γ n Δ → Δ' ⊆ Δ → Builds Γ n Δ'
  | bound {Γ n m Δ} : Builds Γ n Δ → n ≤ m → Builds Γ m Δ

abbrev Cost (Γ : Set (Wire Ω)) (n : ℕ) (f : Wire Ω) : Prop := Builds Γ n {f}

abbrev RealCost (Γ : Set (Wire Ω)) (n : ℕ) (f : Ω → ℝ) : Prop :=
  Cost Γ n (fun x ↦ (f x : ℂ))

/-- The only input wires for an estimator on a square torus. -/
def rows {L D p : ℕ} [NeZero L] [Fact (1 < L)] : Set (Wire (SquareTorusRows L D p)) :=
  {f | ∃ v s i, f = fun T ↦ T v s i}

variable {Γ Δ Λ : Set (Wire Ω)} {n m : ℕ} {f g : Wire Ω}

theorem wire (hf : f ∈ Γ) : Cost Γ 0 f := by
  exact Builds.read (Set.singleton_subset_iff.mpr hf)

theorem family {ι : Type} [Fintype ι] (F : ι → Wire Ω)
    (h : ∀ i, Cost Γ n (F i)) : Builds Γ (Fintype.card ι * n) (Set.range F) := by
  classical
  have aux (s : Finset ι) : Builds Γ (s.card * n) (F '' (s : Set ι)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, zero_mul, Finset.coe_empty, Set.image_empty]
      exact Builds.read (Set.empty_subset _)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.coe_insert, Set.image_insert_eq,
        ← Set.singleton_union, Set.union_comm]
      exact ih.both (h i)
  simpa using aux Finset.univ

theorem sum {ι : Type} [Fintype ι] (F : ι → Wire Ω)
    (h : ∀ i, Cost Γ n (F i)) : Cost Γ (Fintype.card ι * (n + 1)) (fun x ↦ ∑ i, F i x) := by
  classical
  have aux (s : Finset ι) : Cost Γ (s.card * (n + 1)) (fun x ↦ ∑ i ∈ s, F i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, zero_mul, Finset.sum_empty]
      exact Builds.const 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      exact ((h i).add ih).bound (by rw [Nat.succ_mul]; omega)
  exact aux Finset.univ

theorem prod {ι : Type} [Fintype ι] (F : ι → Wire Ω)
    (h : ∀ i, Cost Γ n (F i)) : Cost Γ (Fintype.card ι * (n + 1)) (fun x ↦ ∏ i, F i x) := by
  classical
  have aux (s : Finset ι) : Cost Γ (s.card * (n + 1)) (fun x ↦ ∏ i ∈ s, F i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
      exact Builds.const 1
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      exact ((h i).mul ih).bound (by rw [Nat.succ_mul]; omega)
  exact aux Finset.univ

theorem real_mul {a b : Ω → ℝ} (ha : RealCost Γ n a) (hb : RealCost Γ m b) :
    RealCost Γ (n + m + 1) (fun x ↦ a x * b x) := by
  simpa only [RealCost, Complex.ofReal_mul] using (Builds.mul ha hb)

theorem real_div {a b : Ω → ℝ} (ha : RealCost Γ n a) (hb : RealCost Γ m b) :
    RealCost Γ (n + m + 1) (fun x ↦ a x / b x) := by
  simpa only [RealCost, Complex.ofReal_div] using (Builds.div ha hb)

theorem real_sub {a b : Ω → ℝ} (ha : RealCost Γ n a) (hb : RealCost Γ m b) :
    RealCost Γ (n + m + 1) (fun x ↦ a x - b x) := by
  simpa only [RealCost, Complex.ofReal_sub] using (Builds.sub ha hb)

end PEPSProofs.Circuit
