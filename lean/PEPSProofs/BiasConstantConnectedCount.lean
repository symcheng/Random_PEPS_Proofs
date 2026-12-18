import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! Connected spanning edge sets in the proof of `bias:prop:partialsix`.
The powerset sum gives the area and boundary factors in `bias:eq:contourcriterion`. -/

open SimpleGraph PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.BiasConstant

/-- Edge subsets of `G` that connect all vertices, including every vertex of the support. -/
noncomputable def spanningSets {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter fun F ↦ (fromEdgeSet (F : Set (Sym2 V))).Connected

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_spanningSets {F : Finset (Sym2 V)} :
    F ∈ spanningSets G ↔ F ⊆ G.edgeFinset ∧ (fromEdgeSet (F : Set (Sym2 V))).Connected := by
  classical
  simp only [spanningSets, Finset.mem_filter, Finset.mem_powerset]

theorem card_le_of_mem_spanningSets {F : Finset (Sym2 V)} (hF : F ∈ spanningSets G) :
    Fintype.card V ≤ F.card + 1 := by
  have h := ((mem_spanningSets G).mp hF).2.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, edgeSet_fromEdgeSet] at h
  simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using
    h.trans (Nat.add_le_add_right (Nat.card_mono F.finite_toSet Set.sdiff_subset) 1)

/-- Weight each spanning connected set by at least one, then sum over all edge sets. -/
theorem spanningSets_card_le :
    ((spanningSets G).card : ℝ) ≤ 4 * 5 ^ G.edgeFinset.card / 4 ^ Fintype.card V := by
  have hsum : ∑ F ∈ G.edgeFinset.powerset, (4 : ℝ) ^ F.card = 5 ^ G.edgeFinset.card := by
    simpa only [Finset.prod_const, show (1 : ℝ) + 4 = 5 by norm_num] using
      (Finset.prod_one_add (f := fun _ ↦ (4 : ℝ)) G.edgeFinset).symm
  have hsub : spanningSets G ⊆ G.edgeFinset.powerset :=
    fun _ hF ↦ Finset.mem_powerset.mpr ((mem_spanningSets G).mp hF).1
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 ^ Fintype.card V)).mpr
  calc
    _ = ∑ _F ∈ spanningSets G, (4 : ℝ) ^ Fintype.card V := by simp
    _ ≤ ∑ F ∈ spanningSets G, 4 ^ (F.card + 1) := Finset.sum_le_sum fun _ hF ↦
      pow_le_pow_right₀ (by norm_num) (card_le_of_mem_spanningSets G hF)
    _ ≤ ∑ F ∈ G.edgeFinset.powerset, 4 ^ (F.card + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = _ := by simp_rw [pow_succ, ← Finset.sum_mul, hsum, mul_comm]

/-- On the square torus, `2 |E(K)| + |∂K| = 4 |K|` separates the two weights. -/
theorem spanningSets_le {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (K : Finset (TorusVertex L L)) :
    ((spanningSets ((torusGraph L L).induce (K : Set (TorusVertex L L)))).card : ℝ) ≤
      4 * ((25 : ℝ) / 4) ^ K.card *
        (5 : ℝ) ^ (-((supportBoundaryCount (torusGraph L L) K : ℝ) / 2)) := by
  let H := (torusGraph L L).induce (K : Set (TorusVertex L L))
  let b := supportBoundaryCount (torusGraph L L) K
  have hcount := supportBoundaryCount_add_twice_internal (torusGraph L L) K
  rw [show (∑ v ∈ K, (torusGraph L L).degree v) = 4 * K.card by
    simp [torus_degree_four, Nat.mul_comm]] at hcount
  have hdeg : (b : ℝ) + 2 * H.edgeFinset.card = 4 * (K.card : ℝ) := by
    exact_mod_cast hcount
  have hpow : (5 : ℝ) ^ H.edgeFinset.card = 25 ^ K.card * 5 ^ (-((b : ℝ) / 2)) := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast 5 H.edgeFinset.card,
      ← Real.rpow_natCast 5 (2 * K.card), ← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]
    congr 1
    push_cast
    linarith only [hdeg]
  refine (spanningSets_card_le H).trans_eq ?_
  rw [show Fintype.card ↥(K : Set (TorusVertex L L)) = K.card from Fintype.card_coe K,
    hpow, div_pow]
  ring

end PEPSProofs.BiasConstant
