import PEPSProofs.CheckerboardSevenBondWindows
import PEPSProofs.ReadoutDeletionEightShapeComponent

/-! Open-strip transfer using finite weighted sums. The last two observations
can repeat the first two without imposing periodicity on the hidden states. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

variable {I X : Type*} [Fintype I] [Fintype X]

/-- One lower bound for all nonnegative tests on the observations.
The single realization must serve the entire family, including conflicting
observations. This formulation avoids a product sample space. -/
def Realizable (accepts : I → X → Prop) (cost : I → ℝ) : Prop :=
  ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
    ∃ x, (∑ i, w i * Real.exp (cost i)) ≤ ∑ i, if accepts i x then w i else 0

omit [Fintype I] in
theorem choose_by_average (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (g : X → ℝ) : ∃ x, (∑ y, p y * g y) ≤ g x := by
  have ne : (Finset.univ : Finset X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨x, _, h⟩ := Finset.exists_max_image Finset.univ g ne
  refine ⟨x, (Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (h y hy) (hp y)).trans ?_⟩
  rw [← Finset.sum_mul, hs, one_mul]

theorem choose_weighted (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (g : I → X → ℝ) (f : I → ℝ) (hf : ∀ i, f i ≤ ∑ y, p y * g i y) :
    ∃ x, (∑ i, f i) ≤ ∑ i, g i x := by
  obtain ⟨x, hx⟩ := choose_by_average p hp hs (fun y ↦ ∑ i, g i y)
  refine ⟨x, (Finset.sum_le_sum fun i _ ↦ hf i).trans ?_⟩
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum] using hx

def runValue (v : I → ℕ → X → ℝ) (g : I → ℕ → ℝ) (k t : ℕ) (i : I) (x : X) :=
  v i k x * Real.exp (∑ j ∈ Finset.range t, g i (k + j))

def follows (A : I → ℕ → Finset X) (k t : ℕ) (i : I) (p : ℕ → X) : Prop :=
  ∀ j < t, p j ∈ A i (k + j)

omit [Fintype I] [Fintype X] in
theorem follows_cons (A : I → ℕ → Finset X) (k t : ℕ) (i : I) (x : X) (p : ℕ → X) :
    follows A k (t+1) i (Nat.casesOn · x p) ↔ x ∈ A i k ∧ follows A (k+1) t i p := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _), fun j hj ↦ ?_⟩
    simpa only [Nat.casesOn, show k+1+j = k+(j+1) by omega] using h (j+1) (by omega)
  rintro ⟨hx, hp⟩ (_ | j) hj
  · exact hx
  change p j ∈ A i (k + (j+1))
  rw [show k+(j+1) = k+1+j by omega]
  exact hp j (by omega)

structure Transfer (A : I → ℕ → Finset X) (p : ℕ → X → X → ℝ)
    (v : I → ℕ → X → ℝ) (g : I → ℕ → ℝ) : Prop where
  nonneg : ∀ k x y, 0 ≤ p k x y
  total : ∀ k x, ∑ y, p k x y = 1
  cap : ∀ i k x, v i k x ≤ 1
  zero : ∀ i k x, x ∉ A i k → v i k x = 0
  step : ∀ i k x, x ∈ A i k →
    v i k x * Real.exp (g i k) ≤ ∑ y, p k x y * v i (k+1) y

variable {A : I → ℕ → Finset X} {p : ℕ → X → X → ℝ}
  {v : I → ℕ → X → ℝ} {g : I → ℕ → ℝ}

omit [Fintype I] in
theorem extend_column (h : Transfer A p v g) (k t : ℕ) (i : I) (x : X)
    {w : ℝ} (hw : 0 ≤ w) :
    w * runValue v g k (t+1) i x ≤
      ∑ y, p k x y * ((if x ∈ A i k then w else 0) * runValue v g (k+1) t i y) := by
  by_cases hx : x ∈ A i k
  · simp only [runValue, ite_eq_left hx]
    rw [Finset.sum_range_succ', Nat.add_zero, Real.exp_add]
    have hh : (∑ j ∈ Finset.range t, g i (k+(j+1))) =
        ∑ j ∈ Finset.range t, g i (k+1+j) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (g i) (by omega)
    rw [hh]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.step i k x hx)
        (Real.exp_pos (∑ j ∈ Finset.range t, g i (k + 1 + j))).le) hw).trans_eq ?_)
    · exact le_of_eq (by ring)
    · rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp [runValue, hx, h.zero i k x hx]

theorem open_path (h : Transfer A p v g) (t k : ℕ) (x : X)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : ℕ → X, (∑ i, w i * runValue v g k t i x) ≤
      ∑ i, if follows A k t i z then w i else 0 := by
  induction t generalizing k x w with
  | zero =>
    refine ⟨fun _ ↦ x, Finset.sum_le_sum fun i _ ↦ ?_⟩
    simpa [runValue, follows] using mul_le_of_le_one_right (hw i) (h.cap i k x)
  | succ t ih =>
    let w' (i : I) := if x ∈ A i k then w i else 0
    have hn (i : I) : 0 ≤ w' i := by unfold w'; split; exact hw i; exact le_rfl
    obtain ⟨y, hy⟩ := choose_weighted (p k x) (h.nonneg k x) (h.total k x)
      (fun i y ↦ w' i * runValue v g (k+1) t i y) _ (fun i ↦ extend_column h k t i x (hw i))
    obtain ⟨z, hz⟩ := ih (k+1) y w' hn
    refine ⟨(Nat.casesOn · x z), (hy.trans hz).trans_eq (Finset.sum_congr rfl ?_)⟩
    intro i _
    rw [show follows A k (t+1) i _ ↔ _ from follows_cons A k t i x z]
    unfold w'
    split_ifs <;> tauto

theorem realize_chain (h : Transfer A p v g) (t : ℕ) (init : X → ℝ)
    (hn : ∀ x, 0 ≤ init x) (hs : ∑ x, init x = 1)
    (b : I → ℝ) (hb : ∀ i, Real.exp (b i) ≤ ∑ x, init x * v i 0 x) :
    Realizable (follows A 0 t) (fun i ↦ b i + ∑ j ∈ Finset.range t, g i j) := by
  intro w hw
  have he (i : I) : w i * Real.exp (b i + ∑ j ∈ Finset.range t, g i j) ≤
      ∑ x, init x * (w i * runValue v g 0 t i x) := by
    rw [Real.exp_add]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb i) (Real.exp_pos _).le) (hw i)).trans_eq ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [runValue, Nat.zero_add]
    ring
  obtain ⟨x, hx⟩ := choose_weighted init hn hs (fun i x ↦ w i * runValue v g 0 t i x) _ he
  obtain ⟨z, hz⟩ := open_path h t 0 x w hw
  exact ⟨z, hx.trans hz⟩

omit [Fintype X] in
theorem realize_family {J : Type*} [Nonempty X] (E : J → I → X → Prop)
    (c : J → I → ℝ) (hc : ∀ j, Realizable (E j) (c j)) (T : Finset J) :
    Realizable (fun i (z : J → X) ↦ ∀ j ∈ T, E j i (z j)) (fun i ↦ ∑ j ∈ T, c j i) := by
  induction T using Finset.induction_on with
  | empty =>
    intro w _
    refine ⟨fun _ ↦ Classical.arbitrary X, ?_⟩
    simp
  | @insert j T hj ih =>
    intro w hw
    let u (i : I) := w i * Real.exp (∑ k ∈ T, c k i)
    obtain ⟨x, hx⟩ := hc j u (fun i ↦ mul_nonneg (hw i) (Real.exp_pos _).le)
    let w' (i : I) := if E j i x then w i else 0
    obtain ⟨z, hz⟩ := ih w' (fun i ↦ by unfold w'; split; exact hw i; exact le_rfl)
    refine ⟨Function.update z j x, ?_⟩
    refine le_trans (b := ∑ i, u i * Real.exp (c j i)) ?_ (hx.trans ?_)
    · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only
      rw [Finset.sum_insert hj, Real.exp_add]
      unfold u
      ring
    refine le_trans ?_ (hz.trans_eq (Finset.sum_congr rfl ?_))
    · exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by simp [w', u, ite_mul])
    intro i _
    have he : (∀ k ∈ insert j T, E k i (Function.update z j x k)) ↔
        E j i x ∧ ∀ k ∈ T, E k i (z k) := by
      rw [Finset.forall_mem_insert, Function.update_self]
      apply and_congr_right
      intro _
      exact forall_congr' fun k ↦ forall_congr' fun hk ↦ by
        rw [Function.update_of_ne (show k ≠ j from fun e ↦ hj (e ▸ hk))]
    dsimp only
    simp only [he]
    unfold w'
    split_ifs <;> tauto

omit [Fintype X] in
theorem realizable_sum {E : I → X → Prop} {c : I → ℝ} (hr : Realizable E c)
    (hu : ∀ x i j, E i x → E j x → i = j) : ∑ i, Real.exp (c i) ≤ 1 := by
  obtain ⟨x, hx⟩ := hr (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  simp only [one_mul, Finset.sum_boole] at hx
  have hn : (Finset.univ.filter fun i ↦ E i x).card ≤ 1 := by
    exact Finset.card_le_one.mpr fun i hi j hj ↦ hu x i j
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  exact hx.trans (by exact_mod_cast hn)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
