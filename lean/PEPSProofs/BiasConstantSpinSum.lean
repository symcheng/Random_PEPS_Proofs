import PEPSProofs.BiasConstantTreeKernel

/-! From the local row test to a uniform bound on the spin sum over a
connected graph of maximum degree four, as in `bias:prop:partialsix`. -/

open SimpleGraph

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V S : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Group the two half-bond factors of every edge by their vertex. -/
theorem prod_half_bonds (w : V → ℝ) :
    (∏ e ∈ G.edgeFinset, ∏ v ∈ e.toFinset, w v) =
      ∏ v, w v ^ G.degree v := by
  calc
    _ = ∏ v, ∏ _e ∈ G.incidenceFinset v, w v := by
      apply Finset.prod_comm' (f := fun _ v ↦ w v)
      intro e v
      simp only [Finset.mem_univ, and_true, incidenceFinset_eq_filter, Finset.mem_filter,
        Sym2.mem_toFinset]
    _ = _ := by simp only [Finset.prod_const, card_incidenceFinset_eq_degree]

variable (M : WickModel S)

def WickModel.normalized (x : V → S) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ M.B (x u) (x v), fun _ _ ↦ M.B_symm _ _⟩

/-- Recover the original marked-edge weight from the normalized kernel. -/
def WickModel.bond (x : V → S) (e : Sym2 V) : ℝ :=
  M.normalized x e * ∏ v ∈ e.toFinset, M.w (x v)

omit [Fintype V] in
theorem WickModel.bond_eq (x : V → S) {u v : V} (huv : u ≠ v) :
    M.bond x s(u, v) = M.B (x u) (x v) * (M.w (x u) * M.w (x v)) := by
  rw [bond, Sym2.toFinset_mk_eq, Finset.prod_pair huv]
  rfl

theorem WickModel.weight_le_kernel {o : V} (T : WickParent G o) (x : V → S) :
    (∏ v, M.A (x v)) * (∏ e ∈ G.edgeFinset, M.bond x e) ≤ ∏ v, M.kernel T v x := by
  have hp := T.prune (M.normalized x)
    (by rintro ⟨a,b⟩; exact M.B_nonneg _ _) (by rintro ⟨a,b⟩; exact M.B_le _ _)
  simp only [bond, Finset.prod_mul_distrib, prod_half_bonds G (fun v ↦ M.w (x v)),
    M.prod_kernel T x]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right hp (mul_nonneg
    (Finset.prod_nonneg fun v _ ↦ M.A_nonneg _)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (M.w_nonneg _) _))

variable [Fintype S] [Nonempty S]

def WickModel.spinSum (F : Finset (Sym2 V)) : ℝ :=
  ∑ x : V → S, (∏ v, M.A (x v)) * ∏ e ∈ F, M.bond x e

/-- The row bound at most 1.056 pays for every nonroot vertex.
No tree multiplicity appears, because one parent map suffices. -/
theorem WickModel.spinSum_le (hr : M.Rows) (hc : G.Connected) (hd : ∀ v, G.degree v ≤ 4) :
    M.spinSum G.edgeFinset ≤ M.rootCost * 1.056 ^ Fintype.card V := by
  obtain ⟨o⟩ := hc.nonempty
  obtain ⟨T⟩ := wickParent_exists hc o
  exact (Finset.sum_le_sum fun x _ ↦ M.weight_le_kernel G T x).trans (M.tree_bound T hr hd)

end PEPSProofs.BiasConstant
