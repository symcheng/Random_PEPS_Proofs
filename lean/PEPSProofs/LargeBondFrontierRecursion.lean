import PEPSProofs.FrontierContactUniform
import PEPSProofs.FrontierDetachedHaar
import PEPSProofs.FrontierUniformInitial
import PEPSProofs.LargeBondFrontierCertificate

/-! Propagate the high bond dimension certificate on actual cut profiles. -/

open scoped BigOperators

namespace PEPSProofs.LargeBondFrontier.Regime

open FrontierFive (Cut Profile fresh rootTypes neighborTypes spectatorCases)

variable (r : Regime)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private def rootWeight (D : ℕ) (c : Cut G) (v : V) : ℚ :=
  r.weight D (c.profile v).1 (c.profile v).2

def frontierWeight (D : ℕ) (c : Cut G) : ℚ :=
  ∏ v, r.rootWeight D c v

private def spectatorWeight (D : ℕ) (c : Cut G) (x : V) : ℚ :=
  ∏ v ∈ Finset.univ.erase x, r.rootWeight D c v

private theorem weight_zero_selected (D t : ℕ) : r.weight D 0 t = 1 := by
  rfl

private theorem rootWeight_removed (D : ℕ) (c : Cut G) (v : V) (h : v ∈ c.removed) :
    r.rootWeight D c v = 1 := by
  simp [rootWeight, Cut.profile, c.selectedAt_eq_empty_of_removed v h, weight_zero_selected]

private theorem rootWeight_eraseRoot_matrix_off_fresh (D : ℕ) (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) {v : V} (hv : v ∉ c.freshNeighbors x)
    (hneq : v ≠ x) : r.rootWeight D (c.eraseRoot x J hJ true) v = r.rootWeight D c v := by
  by_cases hOld : v ∈ c.removed
  · rw [r.rootWeight_removed D c v hOld,
      r.rootWeight_removed D (c.eraseRoot x J hJ true) v (Finset.mem_insert_of_mem hOld)]
  · have hAdj : ¬G.Adj v x := fun h ↦
      hv (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x v).mpr h.symm, hOld⟩)
    have hNotJ : v ∉ J := fun h ↦ hv (hJ h)
    unfold rootWeight Cut.profile
    rw [Cut.selectedAt_eraseRoot, Cut.cutNeighbors_eraseRoot]
    simp [hAdj, hNotJ, hneq]

private theorem rootWeight_eraseRoot_scalar_not_selected (D : ℕ) (c : Cut G) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) {v : V} (hv : v ∉ J) :
    r.rootWeight D (c.eraseRoot x J hJ false) v = 1 := by
  simp [rootWeight, Cut.profile, Cut.selectedAt_eraseRoot, hv, weight_zero_selected]

private theorem spectatorWeight_pos {D : ℕ} (hD : 0 < D) (c : Cut G) (x : V) : 0 < r.spectatorWeight D c x :=
  Finset.prod_pos fun _ _ ↦ r.weight_pos hD _ _

theorem frontierWeight_pos {D : ℕ} (hD : 0 < D) (c : Cut G) : 0 < r.frontierWeight D c :=
  Finset.prod_pos fun _ _ ↦ r.weight_pos hD _ _

private theorem frontierWeight_eq (D : ℕ) (c : Cut G) (x : V) :
    r.frontierWeight D c = r.rootWeight D c x * r.spectatorWeight D c x := by
  rw [frontierWeight, spectatorWeight, mul_comm,
    Finset.prod_erase_mul _ _ (Finset.mem_univ x)]

private def matrixKeptWeight (D : ℕ) (c : Cut G) (v : V) : ℚ :=
  r.weight D ((c.profile v).1 + 1) (c.profile v).2 / r.rootWeight D c v

private def matrixTracedWeight (D : ℕ) (c : Cut G) (v : V) : ℚ :=
  r.weight D (c.profile v).1 ((c.profile v).2 + 1) / r.rootWeight D c v

private def scalarKeptWeight (D : ℕ) (c : Cut G) (v : V) : ℚ :=
  r.weight D 1 ((c.profile v).1 + (c.profile v).2)

private theorem frontierWeight_eraseRoot_matrix {D : ℕ} (hD : 0 < D) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    r.frontierWeight D (c.eraseRoot x J hJ true) =
      r.spectatorWeight D c x *
        ∏ v ∈ c.freshNeighbors x, if v ∈ J then r.matrixKeptWeight D c v else r.matrixTracedWeight D c v := by
  let ratio := fun v ↦ if v ∈ J then r.matrixKeptWeight D c v else r.matrixTracedWeight D c v
  have hself : x ∉ c.freshNeighbors x := fun h ↦
    G.irrefl ((G.mem_neighborFinset x x).mp (Finset.mem_sdiff.mp h).1)
  have hweight (v : V) : r.rootWeight D (c.eraseRoot x J hJ true) v =
      (if v ≠ x then r.rootWeight D c v else 1) *
        (if v ∈ c.freshNeighbors x then ratio v else 1) := by
    by_cases heq : v = x
    · subst v
      simp [hself, r.rootWeight_removed D (c.eraseRoot x J hJ true) x (Finset.mem_insert_self x c.removed)]
    · by_cases hfresh : v ∈ c.freshNeighbors x
      · have hprofile := c.profile_eraseRoot_matrix_in_fresh x J hJ hx hfresh
        have hw : r.rootWeight D c v ≠ 0 := (r.weight_pos hD (c.profile v).1 (c.profile v).2).ne'
        by_cases hmem : v ∈ J
        · rw [rootWeight, hprofile]
          simp [heq, hfresh, hmem, ratio, matrixKeptWeight, ← mul_div_assoc, hw]
        · rw [rootWeight, hprofile]
          simp [heq, hfresh, hmem, ratio, matrixTracedWeight, ← mul_div_assoc, hw]
      · simp [heq, hfresh, r.rootWeight_eraseRoot_matrix_off_fresh D c x J hJ hfresh heq]
  have herase : (Finset.univ.filter fun v : V ↦ v ≠ x) = Finset.univ.erase x := by
    ext v
    simp
  unfold frontierWeight
  simp_rw [hweight]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, herase]
  simp [spectatorWeight, ratio]

private theorem frontierWeight_eraseRoot_scalar {D : ℕ} (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    r.frontierWeight D (c.eraseRoot x J hJ false) = ∏ v ∈ J, r.scalarKeptWeight D c v := by
  unfold frontierWeight
  rw [← Finset.prod_subset (Finset.subset_univ J)]
  · apply Finset.prod_congr rfl
    intro v hv
    rw [rootWeight, c.profile_eraseRoot_scalar_selected x J hJ hx hv]
    rfl
  · intro v _ hv
    exact r.rootWeight_eraseRoot_scalar_not_selected D c x J hJ hv

private def choiceCoefficient (D : ℕ) (c : Cut G) (x : V) (J : Finset V) : ℚ :=
  (1 / (D : ℚ)) ^ ((c.freshNeighbors x) \ J).card

omit [Fintype V] in
private theorem prod_insert_or_trace (P J : Finset V) (hJ : J ⊆ P)
    (kept traced : V → ℚ) :
    (∏ v ∈ P, if v ∈ J then kept v else traced v) =
      (∏ v ∈ J, kept v) * ∏ v ∈ P \ J, traced v := by
  rw [← Finset.prod_sdiff (f := fun v ↦ if v ∈ J then kept v else traced v) hJ, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [hv]
  · apply Finset.prod_congr rfl
    intro v hv
    simp [(Finset.mem_sdiff.mp hv).2]

private theorem matrix_all_choices_weight {D : ℕ} (hD : 0 < D) (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ (c.freshNeighbors x).powerset,
      choiceCoefficient D c x J * r.frontierWeight D (c.child x J true)) =
      r.spectatorWeight D c x *
        ∏ v ∈ c.freshNeighbors x, (r.matrixKeptWeight D c v + r.matrixTracedWeight D c v / (D : ℚ)) := by
  rw [Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hsub := Finset.mem_powerset.mp hJ
  rw [c.child_eq_eraseRoot x J hsub, r.frontierWeight_eraseRoot_matrix hD c x hx J hsub,
    prod_insert_or_trace _ _ hsub]
  have hprod : ∏ v ∈ c.freshNeighbors x \ J, r.matrixTracedWeight D c v / (D : ℚ) =
      (∏ v ∈ c.freshNeighbors x \ J, r.matrixTracedWeight D c v) * choiceCoefficient D c x J := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, choiceCoefficient, one_mul]
  rw [hprod]
  ring

private theorem scalar_all_choices_weight {D : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ (c.freshNeighbors x).powerset,
      choiceCoefficient D c x J * r.frontierWeight D (c.child x J false)) =
      ∏ v ∈ c.freshNeighbors x, (r.scalarKeptWeight D c v + 1 / (D : ℚ)) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro J hJ
  have hsub := Finset.mem_powerset.mp hJ
  rw [c.child_eq_eraseRoot x J hsub, r.frontierWeight_eraseRoot_scalar (D := D) c x hx J hsub,
    Finset.prod_const, choiceCoefficient, mul_comm]

private theorem scalar_choices_weight {D : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ c.scalarChoices x, choiceCoefficient D c x J * r.frontierWeight D (c.child x J false)) =
      (∏ v ∈ c.freshNeighbors x, (r.scalarKeptWeight D c v + 1 / (D : ℚ))) -
        (1 / (D : ℚ)) ^ (c.freshNeighbors x).card := by
  have hsub : ∅ ⊆ c.freshNeighbors x := Finset.empty_subset _
  have hzero := Finset.sum_erase_add (c.freshNeighbors x).powerset
    (fun J ↦ choiceCoefficient D c x J * r.frontierWeight D (c.child x J false))
    (Finset.mem_powerset.mpr hsub)
  rw [r.scalar_all_choices_weight (D := D) c x hx, c.child_eq_eraseRoot x ∅ hsub,
    r.frontierWeight_eraseRoot_scalar (D := D) c x hx ∅ hsub] at hzero
  simp only [Finset.prod_empty, mul_one, choiceCoefficient, Finset.sdiff_empty] at hzero
  exact eq_sub_of_add_eq hzero

private theorem matrix_choices_weight {D : ℕ} (hD : 0 < D) (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (∑ J ∈ c.matrixChoices x, choiceCoefficient D c x J * r.frontierWeight D (c.child x J true)) =
      r.spectatorWeight D c x *
        ((∏ v ∈ c.freshNeighbors x, (r.matrixKeptWeight D c v + r.matrixTracedWeight D c v / (D : ℚ))) -
          if c.spectatorSites x = ∅ then (1 / (D : ℚ)) ^ (c.freshNeighbors x).card else 0) := by
  by_cases hspec : c.spectatorSites x = ∅
  · have hsub : ∅ ⊆ c.freshNeighbors x := Finset.empty_subset _
    have hmzero : ∏ v ∈ c.freshNeighbors x, r.matrixTracedWeight D c v = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      have hadj := (G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp hv).1
      have hn : ¬0 < (c.profile v).1 := fun h ↦
        Finset.notMem_empty v (hspec ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ _⟩, h⟩)
      simp [matrixTracedWeight, rootWeight, Nat.eq_zero_of_not_pos hn, weight_zero_selected]
    have hzero := Finset.sum_erase_add (c.freshNeighbors x).powerset
      (fun J ↦ choiceCoefficient D c x J * r.frontierWeight D (c.child x J true))
      (Finset.mem_powerset.mpr hsub)
    rw [r.matrix_all_choices_weight hD c x hx, c.child_eq_eraseRoot x ∅ hsub,
      r.frontierWeight_eraseRoot_matrix hD c x hx ∅ hsub] at hzero
    simp only [Finset.notMem_empty, ite_false, hmzero, mul_one, choiceCoefficient,
      Finset.sdiff_empty] at hzero
    rw [Cut.matrixChoices, ite_eq_left hspec, ite_eq_left hspec, mul_sub, mul_comm _ ((_ / _) ^ _)]
    exact eq_sub_of_add_eq hzero
  · simpa [Cut.matrixChoices, hspec] using r.matrix_all_choices_weight hD c x hx

private theorem nearSpectators_subset (c : Cut G) (x : V) :
    c.neighborSpectatorSites x ⊆ c.spectatorSites x := by
  intro v hv
  obtain ⟨hfresh, hsel⟩ := Finset.mem_filter.mp hv
  have hAdj := (G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp hfresh).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hAdj.ne', Finset.mem_univ _⟩, hsel⟩

private theorem certificateNearSpectators (c : Cut G) (x : V) (hx : G.degree x = 4) :
    ((c.certificateNeighbors x hx).val.filter fun t ↦ 0 < t.1) =
      (c.neighborSpectatorSites x).val.map c.profile :=
  Multiset.filter_map (p := fun t : Profile ↦ 0 < t.1) _ _

private theorem vacuumGuard_eq (c : Cut G) (x : V) (hdegree : G.degree x = 4) :
    (!c.hasOnlyDistantSpectators x &&
      (((c.certificateNeighbors x hdegree).val.filter fun t ↦ 0 < t.1).card == 0)) =
        decide (c.spectatorSites x = ∅) := by
  rw [certificateNearSpectators c x hdegree, Multiset.card_map]
  by_cases hspec : c.spectatorSites x = ∅
  · have hn : c.neighborSpectatorSites x = ∅ :=
      Finset.subset_empty.mp (hspec ▸ nearSpectators_subset c x)
    simp [Cut.hasOnlyDistantSpectators, hspec, hn]
  · by_cases hnear : c.neighborSpectatorSites x = ∅
    · simp [Cut.hasOnlyDistantSpectators, hnear, hspec, Finset.nonempty_iff_ne_empty]
    · simp [Cut.hasOnlyDistantSpectators, hnear, hspec]

private theorem matrixChoices_eq_input {D : ℕ} (hD : 0 < D) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (hdegree : G.degree x = 4) :
    (∑ J ∈ c.matrixChoices x, choiceCoefficient D c x J * r.frontierWeight D (c.child x J true)) =
      r.spectatorWeight D c x * r.matrixInput D (c.certificateNeighbors x hdegree).val
        (c.hasOnlyDistantSpectators x) := by
  rw [r.matrix_choices_weight hD c x hx, r.matrixInput_eq hD, vacuumGuard_eq c x hdegree]
  have hprod :
      (((c.certificateNeighbors x hdegree).val.map fun t ↦
        (r.weight D t.1 (t.2 + 1) / D + r.weight D (t.1 + 1) t.2) / r.weight D t.1 t.2).prod) =
        ∏ v ∈ c.freshNeighbors x, (r.matrixKeptWeight D c v + r.matrixTracedWeight D c v / D) := by
    simp only [Cut.certificateNeighbors, Multiset.map_map, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro v _
    unfold matrixKeptWeight matrixTracedWeight rootWeight
    ring
  rw [hprod]
  simp only [Cut.certificateNeighbors, Multiset.card_map, Finset.card_val, decide_eq_true_eq, one_div_pow]

private theorem scalarChoices_eq_input (D : ℕ) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (hdegree : G.degree x = 4) :
    (∑ J ∈ c.scalarChoices x, choiceCoefficient D c x J * r.frontierWeight D (c.child x J false)) =
      r.scalarInput D (c.certificateNeighbors x hdegree).val := by
  rw [r.scalar_choices_weight c x hx, r.scalarInput_eq]
  simp only [Cut.certificateNeighbors, Multiset.card_map, Multiset.map_map, Function.comp_apply, one_div_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact add_comm _ _

/-- The product frontier bound is independent of the number of vertices. -/
theorem frontierWeight_le_one {D : ℕ} (hD : 0 < D) (c : Cut G) : r.frontierWeight D c ≤ 1 :=
  Finset.prod_le_one₀ (fun v _ ↦ (r.weight_pos hD (c.profile v).1 (c.profile v).2).le)
    (fun v _ ↦ r.weight_le_one hD (c.profile v).1 (c.profile v).2)

private theorem spectatorHaar_nonneg {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p)
    (c : Cut G) (x : V) :
    0 ≤ ∏ v ∈ c.spectatorSites x, UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 :=
  Finset.prod_nonneg fun _ hv ↦ haar_nonneg hD hp (Finset.mem_filter.mp hv).2 _

private theorem spectatorHaar_le_adjacent {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p)
    (c : Cut G) (x : V) (hdegree : G.degree x = 4) :
    (∏ v ∈ c.spectatorSites x, UniformFrontier.haar D p (c.profile v).1 (c.profile v).2) ≤
      r.spectatorWeight D c x * r.adjacentFactor D p (c.certificateNeighbors x hdegree).val := by
  let ratio := fun v ↦ r.spectatorRatio D p (c.profile v)
  have hD' : 0 < D := by omega
  have heq (v : V) : UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 =
      r.rootWeight D c v * ratio v := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ (r.weight_pos hD' (c.profile v).1 (c.profile v).2).ne').symm
  have hfull : (∏ v ∈ c.spectatorSites x, r.rootWeight D c v) = r.spectatorWeight D c x := by
    unfold spectatorWeight
    refine Finset.prod_subset (Finset.filter_subset _ _) fun v hv hnot ↦ ?_
    have hz : (c.profile v).1 = 0 := by
      by_contra! hpos
      exact hnot (Finset.mem_filter.mpr ⟨hv, Nat.pos_of_ne_zero hpos⟩)
    simp [rootWeight, hz, weight_zero_selected]
  have hratio : (∏ v ∈ c.spectatorSites x, ratio v) ≤
      ∏ v ∈ c.neighborSpectatorSites x, ratio v := by
    refine Finset.prod_le_prod_of_subset_of_le_one₀ (nearSpectators_subset c x) ?_ ?_
    · exact fun v hv ↦ div_nonneg (haar_nonneg hD hp (Finset.mem_filter.mp hv).2 _)
        (r.weight_pos hD' _ _).le
    · intro v hv _
      apply (div_le_one (r.weight_pos hD' (c.profile v).1 (c.profile v).2)).mpr
      exact (r.haar_le_rate hD hp (Finset.mem_filter.mp hv).2 _).trans
        (mul_le_of_le_one_left (r.weight_pos hD' _ _).le r.rate_le_one)
  have hadj : r.adjacentFactor D p (c.certificateNeighbors x hdegree).val =
      ∏ v ∈ c.neighborSpectatorSites x, ratio v := by
    rw [adjacentFactor, certificateNearSpectators, Multiset.map_map]
    rfl
  simp_rw [heq]
  rw [Finset.prod_mul_distrib, hfull, hadj]
  exact mul_le_mul_of_nonneg_left hratio (r.spectatorWeight_pos hD' c x).le

private theorem charge_nonneg {D p s c : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (hs : 0 < s) :
    0 ≤ UniformFrontier.matrixCharge D p s c ∧ 0 ≤ UniformFrontier.scalarCharge D p s c := by
  let k := UniformFrontier.allRows D p s c
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hD' : (6 : ℚ) ≤ D := by exact_mod_cast hD
  have hD₁ : (1 : ℚ) ≤ D := by linarith
  have hC : (1 : ℚ) ≤ (D : ℚ) ^ c := one_le_pow₀ hD₁
  have hS : (D : ℚ) ≤ (D : ℚ) ^ s := by
    simpa only [pow_one] using pow_le_pow_right₀ hD₁ hs
  have hk : 2 < k := by
    have h : (2 * 1 * 6 : ℚ) ≤ k := by
      dsimp [k, UniformFrontier.allRows, UniformFrontier.bathRows]
      gcongr
      exact hD'.trans hS
    linarith
  have hInv : 0 ≤ FrontierFive.inverseSecond k := by
    unfold FrontierFive.inverseSecond
    positivity [show 0 < k - 1 by linarith, show 0 < k - 2 by linarith]
  have hq : (0 : ℚ) ≤ 1 - 1 / (D : ℚ) ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (D : ℚ) ^ 2 from one_le_pow₀ hD₁)
  have hBath : 0 ≤ UniformFrontier.bathRows D p c := by
    unfold UniformFrontier.bathRows
    positivity
  constructor
  · change 0 ≤ FrontierFive.inverseSecond k * (1 - 1 / (D : ℚ) ^ 2) ^ s /
      UniformFrontier.bathRows D p c
    positivity
  · change 0 ≤ FrontierFive.inverseSecond k * (1 + 2 / k) * UniformFrontier.haar D p s c / k
    positivity [haar_nonneg hD hp hs c, show 0 < k by linarith]

noncomputable def childErrorSum (D : ℕ) (c : Cut G) (x : V) (choices : Finset (Finset V))
    (keep : Bool) (error : Cut G → ℝ) : ℝ :=
  ∑ J ∈ choices, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * error (c.child x J keep)

private theorem childErrorSum_le (D : ℕ) (c : Cut G) (x : V) (choices : Finset (Finset V))
    (keep : Bool) (error : Cut G → ℝ) (K : ℝ)
    (hchild : ∀ J, error (c.child x J keep) ≤ K * (r.frontierWeight D (c.child x J keep) : ℝ)) :
    childErrorSum D c x choices keep error ≤
      K * ((∑ J ∈ choices, choiceCoefficient D c x J * r.frontierWeight D (c.child x J keep) : ℚ) : ℝ) := by
  rw [childErrorSum, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  push_cast [choiceCoefficient]
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hchild J) (by positivity)

/-- Analytic input for the dimension-uniform product recurrence. Each bound
uses the same tensor draw in the two profiles being compared. -/
structure LocalBounds (D p : ℕ) (w : V) (error : Cut G → ℝ) : Prop where
  initial : ∀ c, error c ≤ 4 * (r.frontierWeight D c : ℝ)
  empty : ∀ c, c.selected = ∅ → error c ≤ 0
  contact : ∀ (c : Cut G) (x : V), x ≠ w → 0 < (c.profile x).1 → (c.freshNeighbors x).Nonempty →
    let o := (c.profile x).1
    let t := (c.profile x).2
    let H := ∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)
    let A := (UniformFrontier.matrixCharge D p o t : ℝ) * childErrorSum D c x (c.matrixChoices x) true error
    let B := (UniformFrontier.scalarCharge D p o t : ℝ) * H *
      childErrorSum D c x (c.scalarChoices x) false error
    error c ≤ (Real.sqrt A + Real.sqrt B) ^ 2
  detached : ∀ (c : Cut G) (x : V), x ≠ w → 0 < (c.profile x).1 → c.freshNeighbors x = ∅ →
    error c ≤ (UniformFrontier.haar D p (c.profile x).1 (c.profile x).2 : ℝ) * error (c.child x ∅ true)

set_option maxHeartbeats 900000 in
private theorem contact_step {D p : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p) (hdegree : ∀ v, G.degree v = 4)
    (w : V) (error : Cut G → ℝ) (bounds : r.LocalBounds D p w error)
    (c : Cut G) (x : V) (hne : x ≠ w) (hsel : 0 < (c.profile x).1)
    (hmax : ∀ v, (c.profile v).1 ≤ (c.profile x).1) (hcontact : (c.freshNeighbors x).Nonempty)
    (K : ℝ) (hK : 0 ≤ K)
    (hchild : ∀ J keep, error (c.child x J keep) ≤ K * (r.frontierWeight D (c.child x J keep) : ℝ)) :
    error c ≤ (r.rate : ℝ) * K * (r.frontierWeight D c : ℝ) := by
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  have hD' : 0 < D := by omega
  have hx := c.root_not_removed x hsel
  have hr := c.rootType_mem x (hdegree x) hsel
  have hi : 0 < fresh (c.profile x) :=
    (c.fresh_profile_eq_card x (hdegree x)).symm ▸ Finset.card_pos.mpr hcontact
  let o := (c.profile x).1
  let t := (c.profile x).2
  let ns := c.certificateNeighbors x (hdegree x)
  let other := c.hasOnlyDistantSpectators x
  let W : ℝ := r.spectatorWeight D c x
  let H : ℝ := ∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)
  let A := UniformFrontier.matrixCharge D p o t * r.matrixInput D ns.val other
  let B := UniformFrontier.scalarCharge D p o t * r.scalarInput D ns.val * r.adjacentFactor D p ns.val
  have hW : 0 ≤ W := Rat.cast_nonneg.mpr (r.spectatorWeight_pos hD' c x).le
  have hH₀ : 0 ≤ H := by
    dsimp only [H]
    exact_mod_cast spectatorHaar_nonneg (D := D) (p := p) hD₆ hp c x
  have hH : H ≤ W * (r.adjacentFactor D p ns.val : ℝ) := by
    dsimp only [H, W, ns]
    exact_mod_cast r.spectatorHaar_le_adjacent (D := D) (p := p) hD₆ hp c x (hdegree x)
  obtain ⟨hm, hs⟩ := charge_nonneg (c := t) hD₆ hp hsel
  have hcert : (Real.sqrt (A : ℝ) + Real.sqrt (B : ℝ)) ^ 2 ≤
      (r.rate : ℝ) * (r.rootWeight D c x : ℝ) := by
    simpa only [Rat.cast_mul r.rate, mul_one, A, B, o, t, rootWeight] using
      r.contact_bound_weighted hD hp (c.profile x) hr hi ns (c.certificateNeighbors_mem x hx hdegree hmax)
        other (c.certificate_other_mem x (hdegree x)) 1 le_rfl
  have hmChild := r.childErrorSum_le D c x (c.matrixChoices x) true error K (fun J ↦ hchild J true)
  rw [r.matrixChoices_eq_input hD' c x hx (hdegree x), Rat.cast_mul] at hmChild
  have hsChild := r.childErrorSum_le D c x (c.scalarChoices x) false error K (fun J ↦ hchild J false)
  rw [r.scalarChoices_eq_input D c x hx (hdegree x)] at hsChild
  have hsInput : 0 ≤ r.scalarInput D ns.val := by
    rw [show r.scalarInput D ns.val = _ from (r.scalarChoices_eq_input D c x hx (hdegree x)).symm]
    exact Finset.sum_nonneg fun J _ ↦ mul_nonneg (by unfold choiceCoefficient; positivity)
      (r.frontierWeight_pos hD' (c.child x J false)).le
  have hM : (UniformFrontier.matrixCharge D p o t : ℝ) * childErrorSum D c x (c.matrixChoices x) true error ≤
      (K * W) * (A : ℝ) := calc
    _ ≤ (UniformFrontier.matrixCharge D p o t : ℝ) * (K * (W * (r.matrixInput D ns.val other : ℝ))) :=
      mul_le_mul_of_nonneg_left hmChild (Rat.cast_nonneg.mpr hm)
    _ = _ := by push_cast [A]; ring
  have hS : (UniformFrontier.scalarCharge D p o t : ℝ) * H *
      childErrorSum D c x (c.scalarChoices x) false error ≤ (K * W) * (B : ℝ) := calc
    _ ≤ (UniformFrontier.scalarCharge D p o t : ℝ) * H * (K * (r.scalarInput D ns.val : ℝ)) :=
      mul_le_mul_of_nonneg_left hsChild (mul_nonneg (Rat.cast_nonneg.mpr hs) hH₀)
    _ ≤ (UniformFrontier.scalarCharge D p o t : ℝ) * (W * (r.adjacentFactor D p ns.val : ℝ)) *
        (K * (r.scalarInput D ns.val : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (Rat.cast_nonneg.mpr hs))
        (mul_nonneg hK (Rat.cast_nonneg.mpr hsInput))
    _ = _ := by push_cast [B]; ring
  refine (bounds.contact c x hne hsel hcontact).trans ((Cut.sqrt_add_sq_monotone hM hS).trans ?_)
  rw [Real.sqrt_mul (mul_nonneg hK hW), Real.sqrt_mul (mul_nonneg hK hW),
    ← mul_add, mul_pow, Real.sq_sqrt (mul_nonneg hK hW), r.frontierWeight_eq D c x]
  exact (mul_le_mul_of_nonneg_left hcert (mul_nonneg hK hW)).trans_eq (by push_cast; unfold W; ring)

private theorem detached_step {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (w : V)
    (error : Cut G → ℝ) (bounds : r.LocalBounds D p w error) (c : Cut G) (x : V) (hne : x ≠ w)
    (hsel : 0 < (c.profile x).1) (hcontact : c.freshNeighbors x = ∅) (K : ℝ) (hK : 0 ≤ K)
    (hchild : error (c.child x ∅ true) ≤ K * (r.frontierWeight D (c.child x ∅ true) : ℝ)) :
    error c ≤ (r.rate : ℝ) * K * (r.frontierWeight D c : ℝ) := by
  have hD' : 0 < D := by omega
  have hsub : ∅ ⊆ c.freshNeighbors x := Finset.empty_subset _
  have hw : r.frontierWeight D (c.child x ∅ true) = r.spectatorWeight D c x := by
    rw [c.child_eq_eraseRoot x ∅ hsub, r.frontierWeight_eraseRoot_matrix hD' c x (c.root_not_removed x hsel) ∅ hsub,
      hcontact, Finset.prod_empty, mul_one]
  let h := UniformFrontier.haar D p (c.profile x).1 (c.profile x).2
  let W : ℝ := r.spectatorWeight D c x
  have hcert : (h : ℝ) ≤ (r.rate : ℝ) * (r.rootWeight D c x : ℝ) := by
    dsimp only [h, rootWeight]
    exact_mod_cast r.haar_le_rate hD hp hsel (c.profile x).2
  calc
    _ ≤ (h : ℝ) * error (c.child x ∅ true) := bounds.detached c x hne hsel hcontact
    _ ≤ (h : ℝ) * (K * W) := by
      rw [hw] at hchild
      exact mul_le_mul_of_nonneg_left hchild (Rat.cast_nonneg.mpr (haar_nonneg hD hp hsel _))
    _ ≤ (r.rate : ℝ) * (r.rootWeight D c x : ℝ) * (K * W) :=
      mul_le_mul_of_nonneg_right hcert (mul_nonneg hK (Rat.cast_nonneg.mpr (r.spectatorWeight_pos hD' c x).le))
    _ = _ := by rw [r.frontierWeight_eq D c x]; push_cast; unfold W; ring

/-- The product bound at every distance above the regime’s reference dimension. -/
theorem projected_frontier_decay {D p : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p) (hdegree : ∀ v, G.degree v = 4)
    (w : V) (error : Cut G → ℝ) (bounds : r.LocalBounds D p w error)
    (n : ℕ) (c : Cut G) (hfar : c.Far w n) :
    error c ≤ 4 * (r.frontierWeight D c : ℝ) * (r.rate : ℝ) ^ n := by
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  have hD' : 0 < D := by omega
  refine Cut.distance_decay_of_deletion w error (fun c ↦ (r.frontierWeight D c : ℝ)) 4 (r.rate : ℝ)
    (by norm_num) (by exact_mod_cast r.rate_pos.le) (fun c ↦ Rat.cast_nonneg.mpr (r.frontierWeight_pos hD' c).le)
    bounds.initial bounds.empty ?_ n c hfar
  intro d x hne hsel hmax K hK hchild
  by_cases hcontact : (d.freshNeighbors x).Nonempty
  · exact r.contact_step hD hp hdegree w error bounds d x hne hsel hmax hcontact K hK hchild
  · exact r.detached_step hD₆ hp w error bounds d x hne hsel
      (Finset.not_nonempty_iff_eq_empty.mp hcontact) K hK (hchild ∅ true)

end PEPSProofs.LargeBondFrontier.Regime

namespace PEPSProofs.LargeBondFrontier.Regime

open FrontierFive (Cut)

variable (r : Regime)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem frontierWeight_eq_selected (D : ℕ) (c : Cut G) :
    (r.frontierWeight D c : ℝ) =
      ∏ v ∈ c.selectedEndpoints, (r.weight D (c.profile v).1 (c.profile v).2 : ℝ) := by
  rw [frontierWeight, Rat.cast_prod]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  have hz : (c.profile v).1 = 0 := by
    by_contra! h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h : 0 < (c.selectedAt v).card)
    exact hv ((c.mem_selectedEndpoints v).mpr ⟨z, Cut.mem_selectedAt.mp hz⟩)
  simp [hz, weight_zero_selected]

set_option maxHeartbeats 900000 in
private theorem gaussianLocalBounds {D p : ℕ} [NeZero D] (hD : 6 ≤ D) (hp : 2 ≤ p)
    (U : Finset V) (w : V) :
    r.LocalBounds (G := G) D p w (fun d ↦ d.gaussianErrorMean (D := D) (p := p) U (insert w U)) where
  initial c := by
    rw [r.frontierWeight_eq_selected]
    refine (c.gaussianErrorMean_initial p hp U (insert w U)).trans ?_
    rw [c.cutHaarListAt_factor_eq p hp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.prod_le_prod₀ (fun v hv ↦ Rat.cast_nonneg.mpr
      (haar_nonneg hD hp (c.selectedEndpoints_profile_pos v hv) _)) (fun v hv ↦ ?_)
    exact_mod_cast (r.haar_le_cap hD hp (c.selectedEndpoints_profile_pos v hv) _).trans
      (mul_le_of_le_one_left (r.weight_pos (by omega : 0 < D) _ _).le
        ((r.haarCap_le_rate _).trans r.rate_le_one))
  empty c hc := (c.gaussianErrorMean_empty hp U (insert w U) hc).le
  contact c x hne hsel _ := by
    by_cases hxU : x ∈ U
    · exact c.gaussianErrorMean_common_active_contact_at (D := D) (by omega) x hp hsel U (insert w U)
        hxU (Finset.mem_insert_of_mem hxU)
    · have hxU' : x ∉ insert w U := fun hx ↦ (Finset.mem_insert.mp hx).elim hne hxU
      rw [c.gaussianErrorMean_of_common_inactive hp x U (insert w U) hsel hxU hxU']
      exact sq_nonneg _
  detached c x hne hsel hzero := by
    by_cases hxU : x ∈ U
    · exact c.gaussianErrorMean_active_detached_at (D := D) (by omega) hp x hsel hzero U (insert w U)
        hxU (Finset.mem_insert_of_mem hxU)
    · have hxU' : x ∉ insert w U := fun hx ↦ (Finset.mem_insert.mp hx).elim hne hxU
      rw [c.gaussianErrorMean_of_common_inactive hp x U (insert w U) hsel hxU hxU']
      exact mul_nonneg (Rat.cast_nonneg.mpr (haar_nonneg hD hp hsel _))
        (MeasureTheory.integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The actual same-draw projected Gaussian error decays uniformly above
the reference bond dimension and for at least two physical rows. -/
theorem gaussianErrorMean_le {D p : ℕ} [NeZero D] (hD : r.base ≤ D) (hp : 2 ≤ p) (hdegree : ∀ v, G.degree v = 4)
    (U : Finset V) (w : V) (t : ℕ) (c : Cut G) (hfar : c.Far w t) :
    c.gaussianErrorMean (D := D) (p := p) U (insert w U) ≤ 4 * (r.rate : ℝ) ^ t := by
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  refine (r.projected_frontier_decay hD hp hdegree w _ (r.gaussianLocalBounds hD₆ hp U w) t c hfar).trans ?_
  have hW : (r.frontierWeight D c : ℝ) ≤ 1 := by
    exact_mod_cast r.frontierWeight_le_one (show 0 < D by omega) c
  calc
    _ ≤ (4 * 1) * (r.rate : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
        (pow_nonneg (by exact_mod_cast r.rate_pos.le) _)
    _ = _ := by rw [mul_one]

end PEPSProofs.LargeBondFrontier.Regime

namespace PEPSProofs.LargeBondFrontier

abbrev frontierWeight := @Regime.frontierWeight Regime.standard
abbrev frontierWeight_pos := @Regime.frontierWeight_pos Regime.standard
abbrev frontierWeight_le_one := @Regime.frontierWeight_le_one Regime.standard
noncomputable abbrev childErrorSum := @Regime.childErrorSum
abbrev LocalBounds := @Regime.LocalBounds Regime.standard
abbrev projected_frontier_decay := @Regime.projected_frontier_decay Regime.standard
abbrev gaussianErrorMean_le := @Regime.gaussianErrorMean_le Regime.standard

end PEPSProofs.LargeBondFrontier
