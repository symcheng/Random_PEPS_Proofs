import PEPSProofs.BiasConstantTreeParent
import PEPSProofs.BiasConstantTreeSum
import Mathlib.Tactic.NormNum

/-! Vertex kernels for the partial Wick spin model of `bias:prop:partialsix`.
The local certificate is isolated from the graph and root estimates. -/

open SimpleGraph

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Site cost, half-bond weight, gauge and normalized bond weight. -/
structure WickModel (S : Type*) where
  A : S → ℝ
  w : S → ℝ
  g : S → ℝ
  B : S → S → ℝ
  A_nonneg : ∀ s, 0 ≤ A s
  w_nonneg : ∀ s, 0 ≤ w s
  g_pos : ∀ s, 0 < g s
  B_nonneg : ∀ s t, 0 ≤ B s t
  B_le : ∀ s t, B s t ≤ 1
  B_symm : ∀ s t, B s t = B t s

variable {V S : Type*} (M : WickModel S)

def WickModel.charge (d j : ℕ) (s : S) : ℝ := M.A s * M.w s ^ d * M.g s ^ j

theorem WickModel.charge_nonneg (d j : ℕ) (s : S) : 0 ≤ M.charge d j s := by
  exact mul_nonneg (mul_nonneg (M.A_nonneg s) (pow_nonneg (M.w_nonneg s) _))
    (pow_nonneg (M.g_pos s).le _)

variable [Fintype S]

/-- The finite local test, in the notation of `bias_partial_wick_check.py`. -/
def WickModel.Rows : Prop :=
  ∀ (x : S) (d j : ℕ), j < d → d ≤ 4 →
    (∑ y, M.B x y * M.charge d j y) ≤ 1.056 * M.g x

/-- A uniform root cost, independent of the size and shape of the graph. -/
def WickModel.rootCost : ℝ :=
  1 + ∑ d ∈ Finset.range 5, ∑ j ∈ Finset.range 5, ∑ s, M.charge d j s

theorem WickModel.rootCost_pos : 0 < M.rootCost := by
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun d _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ M.charge_nonneg d j s)

theorem WickModel.sum_charge_le {d j : ℕ} (hd : d ≤ 4) (hj : j ≤ 4) :
    (∑ s, M.charge d j s) ≤ M.rootCost := by
  have h (a b : ℕ) : 0 ≤ ∑ s, M.charge a b s :=
    Finset.sum_nonneg fun s _ ↦ M.charge_nonneg a b s
  have h' (a : ℕ) : 0 ≤ ∑ b ∈ Finset.range 5, ∑ s, M.charge a b s :=
    Finset.sum_nonneg fun b _ ↦ h a b
  refine (Finset.single_le_sum (f := fun b ↦ ∑ s, M.charge d b s)
    (fun b _ ↦ h d b) (Finset.mem_range.mpr (show j < 5 by omega))).trans ?_
  exact (Finset.single_le_sum (fun a _ ↦ h' a)
    (Finset.mem_range.mpr (show d < 5 by omega))).trans (le_add_of_nonneg_left zero_le_one)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o : V} (T : WickParent G o)

def WickModel.kernel (v : V) (x : V → S) : ℝ :=
  (if v = o then 1 else M.B (x (T.p v)) (x v) / M.g (x (T.p v))) *
    M.charge (G.degree v) (T.children v).card (x v)

omit [Fintype S] in
theorem WickModel.kernel_nonneg (v : V) (x : V → S) : 0 ≤ M.kernel T v x := by
  refine mul_nonneg ?_ (M.charge_nonneg _ _ _)
  split
  · exact zero_le_one
  · exact div_nonneg (M.B_nonneg _ _) (M.g_pos _).le

omit [Fintype S] in
theorem WickModel.kernel_indep (u v : V) (hne : u ≠ v) (hle : G.dist o u ≤ G.dist o v)
    (x : V → S) (s : S) : M.kernel T u (Function.update x v s) = M.kernel T u x := by
  unfold kernel
  rw [Function.update_of_ne hne]
  by_cases h : u = o
  · simp [h]
  have hp : T.p u ≠ v := fun he ↦ by
    have hc := T.closer u h
    rw [he] at hc
    exact hc.not_ge hle
  rw [Function.update_of_ne hp]

theorem WickModel.sum_kernel_le (hr : M.Rows) (hd : ∀ v, G.degree v ≤ 4)
    (v : V) (x : V → S) :
    (∑ y, M.kernel T v (Function.update x v y)) ≤
      (if v = o then M.rootCost else 1) * 1.056 := by
  by_cases hv : v = o
  · have hj : (T.children v).card ≤ 4 := by
      refine (Finset.card_le_card (T.children_subset v)).trans ?_
      rw [G.card_neighborFinset_eq_degree]
      exact hd v
    simp only [kernel, hv, ↓reduceIte, Function.update_self, one_mul]
    subst v
    exact (M.sum_charge_le (hd _) hj).trans
      (le_mul_of_one_le_right M.rootCost_pos.le (by norm_num))
  · have hp : T.p v ≠ v := (T.adj v hv).ne
    simp only [kernel, hv, ↓reduceIte, Function.update_self, Function.update_of_ne hp, one_mul,
      div_mul_eq_mul_div]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact (div_le_iff₀ (M.g_pos _)).mpr (hr _ _ _ (T.children_lt hv) (hd v))

omit [Fintype S] in
theorem WickModel.prod_kernel (x : V → S) :
    (∏ v, M.kernel T v x) =
      (∏ v ∈ Finset.univ.erase o, M.B (x (T.p v)) (x v)) *
        ∏ v, (M.A (x v) * M.w (x v) ^ G.degree v) := by
  let f (v : V) := M.B (x (T.p v)) (x v) / M.g (x (T.p v))
  have he : (∏ v, if v = o then 1 else f v) = ∏ v ∈ Finset.univ.erase o, f v := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o), ite_eq_left rfl, one_mul]
    exact Finset.prod_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_erase.mp hv).1
  have hn : (∏ v ∈ Finset.univ.erase o, M.g (x (T.p v))) ≠ 0 :=
    (Finset.prod_pos fun v _ ↦ M.g_pos _).ne'
  unfold kernel charge
  rw [Finset.prod_mul_distrib, he, Finset.prod_mul_distrib, T.prod_children (fun v ↦ M.g (x v))]
  simp only [f, Finset.prod_div_distrib]
  rw [mul_left_comm, div_mul_cancel₀ _ hn, mul_comm]

theorem WickModel.tree_bound [Nonempty S] (hr : M.Rows) (hd : ∀ v, G.degree v ≤ 4) :
    (∑ x : V → S, ∏ v, M.kernel T v x) ≤ M.rootCost * 1.056 ^ Fintype.card V := by
  have hb (v : V) : 0 ≤ (if v = o then M.rootCost else 1) * 1.056 := by
    refine mul_nonneg ?_ (by norm_num)
    split
    · exact M.rootCost_pos.le
    · exact zero_le_one
  refine (sum_ranked_kernels (G.dist o) (M.kernel T) _ (M.kernel_nonneg T)
    hb (M.sum_kernel_le T hr hd) (M.kernel_indep T)).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  simp

end PEPSProofs.BiasConstant
