import PEPSProofs.BornTiltSymmetry
import PEPSProofs.TorusGuardBox
import PEPSProofs.TorusPrefixCost
import PEPSProofs.ReadoutSeparatedContraction

/-! Exact counted contractions for fixed sharp histories in a torus ball.
The radius and mask affect only the guard and the input indexing. -/

open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open TorusArithmetic (countedRatio run_countedRatio torusActivityContraction
  run_torusActivityContraction torusActivityCount torusActivityCount_le)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

private def bornGuardedBallArithmetic (A : SquareTorusRows L D p) {r : ℕ}
    (hL : 2 * r + 3 ≤ L) (root : TorusVertex L L)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  let target : TorusVertex (2 * r + 3) (2 * r + 3) := (0, 0)
  let S := torusOffsetSupport target (torusSupportOffsets root r U)
  exact torusActivityContraction ((guardedTorusSupportIso hL root target U hU).transportRows A) S

private theorem run_bornGuardedBallArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0) {r : ℕ}
    (hL : 2 * r + 3 ≤ L) (root : TorusVertex L L)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) :
    (bornGuardedBallArithmetic A hL root U hU).run =
      (partialContraction A U, Multiplicative.ofAdd (torusActivityCount (2 * r + 3) D p)) := by
  let _ : NeZero (2 * r + 3) := ⟨by omega⟩
  let _ : Fact (1 < 2 * r + 3) := ⟨by omega⟩
  let _ : Fact (2 < 2 * r + 3) := ⟨by omega⟩
  rw [bornGuardedBallArithmetic, run_torusActivityContraction,
    ← partialContraction_eq_guarded_torus hL hD root (0, 0) A U hU]

/-- Arithmetic of one active-mask contraction at radius `r`. -/
def bornSparseBallCount (L D p r : ℕ) : ℕ := torusActivityCount (min L (2 * r + 3)) D p

variable [Fact (2 < L)]

/-- Contract any active mask in the ball, using a guard torus when it fits
and sweeping the original torus with the same mask otherwise. -/
def bornSparseBallArithmetic (A : SquareTorusRows L D p) (root : TorusVertex L L) (r : ℕ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ :=
  if hL : 2 * r + 3 ≤ L then bornGuardedBallArithmetic A hL root U hU
  else torusActivityContraction A U

theorem run_bornSparseBallArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (root : TorusVertex L L) (r : ℕ) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    (bornSparseBallArithmetic A root r U hU).run =
      (partialContraction A U, Multiplicative.ofAdd (bornSparseBallCount L D p r)) := by
  unfold bornSparseBallArithmetic bornSparseBallCount
  by_cases hL : 2 * r + 3 ≤ L
  · rw [dite_eq_left hL, run_bornGuardedBallArithmetic A hD hL, min_eq_right hL]
  · rw [dite_eq_right hL, run_torusActivityContraction, min_eq_left (Nat.le_of_not_ge hL)]

omit [Fact (2 < L)] in
private theorem bornSparseBall_insert_subset (root : TorusVertex L L) (r : ℕ)
    {U : Finset (TorusVertex L L)} (hU : U ⊆ torusPrefixBall root r) :
    insert root U ⊆ torusPrefixBall root r :=
  Finset.insert_subset (by simp [torusPrefixBall]) hU

def bornSparseBallRatioCount (L D p r : ℕ) : ℕ := 2 * bornSparseBallCount L D p r + 1

/-- Evaluate the exact insertion ratio on the retained ball mask. -/
def bornSparseBallRatioArithmetic (A : SquareTorusRows L D p) (root : TorusVertex L L) (r : ℕ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ :=
  countedRatio (bornSparseBallArithmetic A root r (insert root U) (bornSparseBall_insert_subset root r hU))
    (bornSparseBallArithmetic A root r U hU)

theorem run_bornSparseBallRatioArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (root : TorusVertex L L) (r : ℕ) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    (bornSparseBallRatioArithmetic A root r U hU).run =
      (torusReadout A root U, Multiplicative.ofAdd (bornSparseBallRatioCount L D p r)) := by
  simpa only [bornSparseBallRatioArithmetic, torusReadout, bornSparseBallRatioCount, two_mul] using
    run_countedRatio _ _ _ _ _ _
      (run_bornSparseBallArithmetic A hD root r (insert root U) (bornSparseBall_insert_subset root r hU))
      (run_bornSparseBallArithmetic A hD root r U hU)

/-- A fixed sharp history changes row indexing only, and has the very same
counted contraction and division costs. -/
def bornSharpBallRatioArithmetic (A : SquareTorusRows L D p) (H : Finset (TorusVertex L L))
    (y : H → Fin p) (root : TorusVertex L L) (r : ℕ) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) : Arithmetic ℝ :=
  bornSparseBallRatioArithmetic (bornDefectRows A H y) root r U hU

theorem run_bornSharpBallRatioArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (root : TorusVertex L L) (r : ℕ)
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) :
    (bornSharpBallRatioArithmetic A H y root r U hU).run =
      (torusReadout (bornDefectRows A H y) root U, Multiplicative.ofAdd (bornSparseBallRatioCount L D p r)) :=
  run_bornSparseBallRatioArithmetic (bornDefectRows A H y) hD root r U hU

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem bornSparseBallCount_le (hL : 0 < L) (hD : 2 ≤ D) (r : ℕ) :
    bornSparseBallCount L D p r ≤ (3 * p + 10) * D ^ (16 * r + 32) := by
  have hM : 0 < min L (2 * r + 3) := lt_min hL (by omega)
  have hMle := min_le_right L (2 * r + 3)
  refine (torusActivityCount_le (p := p) hM hD).trans (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_right (by omega) (by omega)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem bornSparseBallRatioCount_le (hL : 0 < L) (hD : 2 ≤ D) (r : ℕ) :
    bornSparseBallRatioCount L D p r ≤ (6 * p + 21) * D ^ (16 * r + 32) := by
  let K := D ^ (16 * r + 32)
  have h₁ : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  calc
    bornSparseBallRatioCount L D p r ≤ 2 * ((3 * p + 10) * K) + K :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (bornSparseBallCount_le hL hD r)) h₁
    _ = _ := by ring

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
/-- The exponential radius bound is polynomial at the accuracy radius,
including any number of requests at that same radius. -/
theorem bornSparseBallRatioCount_polynomial {N : ℕ} (hN : 0 < N) (hL : 0 < L) (hD : 2 ≤ D)
    (requests : ℕ) {K β ε η : ℝ} (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    let r := prefixRadius N K β ε η
    let a := 32 * Real.log D / β
    ((requests * bornSparseBallRatioCount L D p r : ℕ) : ℝ) ≤
      ((6 * p + 21) * (D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor K β ^ a) *
        (requests : ℝ) * ((N : ℝ) / (ε * η)) ^ a := by
  intro r a
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hc : ((bornSparseBallRatioCount L D p r : ℕ) : ℝ) ≤ (6 * p + 21) * (D : ℝ) ^ (16 * r + 32) := by
    exact_mod_cast (bornSparseBallRatioCount_le (p := p) hL hD r)
  have hpow : (D : ℝ) ^ (16 * r + 32) ≤ ((D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor K β ^ a) *
      ((N : ℝ) / (ε * η)) ^ a := by
    have h := prefix_radius_power_le hN hK hβ hε hε₁ hη hη₁ hd 16 32
    norm_num [r, a] at h ⊢
    exact h
  calc
    _ ≤ (requests : ℝ) * ((6 * p + 21) * (D : ℝ) ^ (16 * r + 32)) := by rw [Nat.cast_mul]; gcongr
    _ ≤ (requests : ℝ) * ((6 * p + 21) *
        (((D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor K β ^ a) * ((N : ℝ) / (ε * η)) ^ a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by ring

section SeparatedSites

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem bornReplicaContraction_eq_partialContraction (A : SiteRows G D p) (hD : D ≠ 0)
    (U : Finset V) :
    normalizedReplicaContraction (fun x ↦ replicaTensor (activityOperators A U x) 1) =
      (partialContraction A U : ℂ) := by
  have hNat : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have h := finite_double_layer_summation (K := Edge G → Fin D)
    (fun v ↦ (Finset.univ : Finset (Fin p ⊕ SiteIndex G D v)))
    (fun v s η ↦ partialAmplitude A U v s (atSite v η))
  have he : _ = doubleContraction (activityOperators A U) := h.trans (by
    unfold doubleContraction
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.prod_congr rfl fun v _ ↦ ?_
    exact partialAmplitude_gram A U v (atSite v i) (atSite v j))
  rw [normalizedReplicaContraction_tensor, doubleContraction_identity,
    div_self (pow_ne_zero _ hNat), mul_one, partialContraction, ← he, Complex.ofReal_re,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Normalized partial contractions multiply across disjoint active sets
with no edge between them, for arbitrary site rows. -/
theorem bornPartialContraction_union_separated (A : SiteRows G D p) (hD : D ≠ 0)
    (U T : Finset V) (hdis : Disjoint U T) (hsep : ∀ x ∈ U, ∀ y ∈ T, ¬G.Adj x y) :
    partialContraction A (U ∪ T) = partialContraction A U * partialContraction A T := by
  let B (S : Finset V) : ReplicaOperators G D := fun x ↦ replicaTensor (activityOperators A S x) 1
  have hId (S : Finset V) (x : V) (hx : x ∉ S) : B S x = 1 := by
    simp [B, activityOperators, hx, replicaTensor_one]
  have hUnion : B (U ∪ T) = fun x ↦ if x ∈ U then B U x else B T x := by
    funext x
    by_cases hx : x ∈ U <;> simp [B, activityOperators, hx]
  have hEdges (x : V) (hx : x ∈ U) (e : IncidentEdge G x) : ¬edgeTouches T e.val := by
    intro h
    have ha := e.val.property.2
    rcases e.property with he | he <;> rcases h with hy | hy
    · exact (Finset.disjoint_left.mp hdis (he.symm ▸ hx)) hy
    · exact hsep x hx _ hy (by simpa only [he] using ha)
    · exact hsep x hx _ hy (by simpa only [he] using ha.symm)
    · exact (Finset.disjoint_left.mp hdis (he.symm ▸ hx)) hy
  have h := normalizedReplicaContraction_factor (B U) (B T) U T hD hdis (hId U) (hId T) hEdges
  rw [← hUnion] at h
  change normalizedReplicaContraction (B (U ∪ T)) =
    normalizedReplicaContraction (B U) * normalizedReplicaContraction (B T) at h
  simp_rw [B, bornReplicaContraction_eq_partialContraction A hD] at h
  exact_mod_cast h

end SeparatedSites

omit [Fact (2 < L)] in
/-- A remote active set separated from the updated mask cancels in the
insertion ratio. -/
theorem bornTorusReadout_union_separated (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (v : TorusVertex L L) (U T : Finset (TorusVertex L L))
    (hdis : Disjoint (insert v U) T)
    (hsep : ∀ x ∈ insert v U, ∀ y ∈ T, ¬(torusGraph L L).Adj x y) (hT : partialContraction A T ≠ 0) :
    torusReadout A v (U ∪ T) = torusReadout A v U := by
  have hsub : U ⊆ insert v U := Finset.subset_insert v U
  rw [torusReadout, torusReadout, ← Finset.insert_union,
    bornPartialContraction_union_separated A hD _ _ hdis hsep,
    bornPartialContraction_union_separated A hD _ _ (hdis.mono_left hsub)
      (fun x hx ↦ hsep x (hsub hx)), mul_div_mul_right _ _ hT]

/-- A radius-zero contraction of the inserted site is enough when the
site has no active neighbors. -/
def bornIsolatedInsertionArithmetic (A : SquareTorusRows L D p) (v : TorusVertex L L) : Arithmetic ℝ :=
  bornSparseBallArithmetic A v 0 {v} (Finset.singleton_subset_iff.mpr (by simp [torusPrefixBall]))

theorem run_bornIsolatedInsertionArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (v : TorusVertex L L) (U : Finset (TorusVertex L L)) (hv : v ∉ U)
    (hsep : ∀ x ∈ U, ¬(torusGraph L L).Adj v x) (hU : partialContraction A U ≠ 0) :
    (bornIsolatedInsertionArithmetic A v).run =
      (torusReadout A v U, Multiplicative.ofAdd (torusActivityCount 3 D p)) := by
  have hL : 3 ≤ L := Nat.succ_le_of_lt (Fact.out (p := 2 < L))
  have h := run_bornSparseBallArithmetic A hD v 0 {v}
    (Finset.singleton_subset_iff.mpr (by simp [torusPrefixBall]))
  have hdis : Disjoint (insert v (∅ : Finset (TorusVertex L L))) U := by simpa using hv
  have hSep' : ∀ x ∈ insert v (∅ : Finset (TorusVertex L L)), ∀ y ∈ U, ¬(torusGraph L L).Adj x y := by
    intro x hx
    have he : x = v := by simpa using hx
    rwa [he]
  have hRatio := bornTorusReadout_union_separated A hD v ∅ U hdis hSep' hU
  have hSingleton : torusReadout A v ∅ = partialContraction A {v} := by
    simp [torusReadout, partialContraction_empty A hD]
  rw [Finset.empty_union, hSingleton] at hRatio
  simpa only [bornIsolatedInsertionArithmetic, bornSparseBallCount, Nat.mul_zero, Nat.zero_add,
    min_eq_right hL, ← hRatio] using h

/-- Sites outside the enlarged ball have no edge to the insertion mask.
Their common contraction cancels, so the counted contraction for the
smaller ball evaluates the required ratio. -/
theorem run_bornSparseBallRatioArithmetic_with_remote (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (v : TorusVertex L L) (r : ℕ) (U T : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall v r) (hRemote : ∀ y ∈ T, y ∉ torusPrefixBall v (r + 1))
    (hT : partialContraction A T ≠ 0) :
    (bornSparseBallRatioArithmetic A v r U hU).run =
      (torusReadout A v (U ∪ T), Multiplicative.ofAdd (bornSparseBallRatioCount L D p r)) := by
  have hBall := bornSparseBall_insert_subset v r hU
  have hClose (x : TorusVertex L L) (hx : x ∈ insert v U) :
      (torusGraph L L).edist v x ≤ r := by simpa [torusPrefixBall] using hBall hx
  have hDis : Disjoint (insert v U) T := Finset.disjoint_left.mpr fun x hx hxT ↦
    hRemote x hxT (by simpa only [torusPrefixBall, Finset.mem_filter, Finset.mem_univ, true_and] using
      (hClose x hx).trans (by exact_mod_cast Nat.le_succ r))
  have hSep (x : TorusVertex L L) (hx : x ∈ insert v U) (y : TorusVertex L L) (hy : y ∈ T) :
      ¬(torusGraph L L).Adj x y := by
    intro ha
    apply hRemote y hy
    simp only [torusPrefixBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.cast_add, Nat.cast_one]
    exact ((torusGraph L L).edist_triangle (u := v) (v := x) (w := y)).trans
      (add_le_add (hClose x hx) (SimpleGraph.edist_eq_one_iff_adj.mpr ha).le)
  rw [run_bornSparseBallRatioArithmetic A hD v r U hU,
    bornTorusReadout_union_separated A hD v U T hDis hSep hT]

omit [Fact (2 < L)] in
private theorem not_adj_of_sparse_separation {X : Finset (TorusVertex L L)}
    {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → σ ≤ (torusGraph L L).dist x z)
    {x z : TorusVertex L L} (hx : x ∈ X) (hz : z ∈ X) : ¬(torusGraph L L).Adj x z := by
  intro hadj
  have hdist : (torusGraph L L).dist x z ≤ 1 := SimpleGraph.dist_le hadj.toWalk
  have h := hsep x hx z hz hadj.ne
  omega

/-- With a separated measured set, the measured-site part of the order has
exact radius-zero ratios, including when the network has pinned rows. -/
theorem run_bornSharpIsolatedInsertionArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H X U : Finset (TorusVertex L L)) (y : H → Fin p) (v : TorusVertex L L)
    (hvX : v ∈ X) (hUX : U ⊆ X) (hvU : v ∉ U) {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → σ ≤ (torusGraph L L).dist x z)
    (hU : partialContraction (bornDefectRows A H y) U ≠ 0) :
    (bornIsolatedInsertionArithmetic (bornDefectRows A H y) v).run =
      (torusReadout (bornDefectRows A H y) v U, Multiplicative.ofAdd (torusActivityCount 3 D p)) :=
  run_bornIsolatedInsertionArithmetic (bornDefectRows A H y) hD v U hvU
    (fun _ hz ↦ not_adj_of_sparse_separation hσ hsep hvX (hUX hz)) hU

omit [Fact (2 < L)] in
private theorem bornSparseTruncatedMask_subset (X P : Finset (TorusVertex L L))
    (v : TorusVertex L L) (r : ℕ) :
    (X ∩ torusPrefixBall v (r + 1)) ∪ (P ∩ torusPrefixBall v r) ⊆ torusPrefixBall v (r + 1) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (Finset.mem_inter.mp hx).2
  · have hClose : (torusGraph L L).edist v x ≤ r := by
      simpa [torusPrefixBall] using (Finset.mem_inter.mp hx).2
    have hLarge : (torusGraph L L).edist v x ≤ (↑(r + 1) : ℕ∞) :=
      hClose.trans (by exact_mod_cast Nat.le_succ r)
    simpa [torusPrefixBall] using hLarge

/-- Keep the ordinary prefix in the radius-`r` ball and the separated
measured sites in the radius-`r + 1` ball. -/
def bornSharpSparseTruncatedInsertionArithmetic (A : SquareTorusRows L D p)
    (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (X P : Finset (TorusVertex L L)) (v : TorusVertex L L) (r : ℕ) : Arithmetic ℝ :=
  bornSharpBallRatioArithmetic A H y v (r + 1)
    ((X ∩ torusPrefixBall v (r + 1)) ∪ (P ∩ torusPrefixBall v r))
    (bornSparseTruncatedMask_subset X P v r)

/-- The radius-`r + 1` computation equals the insertion ratio with all
measured sites retained. Remote measured sites cancel between its two
contractions because they have no edges to either local active set. -/
theorem run_bornSharpSparseTruncatedInsertionArithmetic (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (y : H → Fin p)
    (X P : Finset (TorusVertex L L)) (v : TorusVertex L L) (r : ℕ) {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → σ ≤ (torusGraph L L).dist x z)
    (hNonzero : partialContraction (bornDefectRows A H y) (X \ torusPrefixBall v (r + 1)) ≠ 0) :
    (bornSharpSparseTruncatedInsertionArithmetic A H y X P v r).run =
      (torusReadout (bornDefectRows A H y) v (X ∪ (P ∩ torusPrefixBall v r)),
        Multiplicative.ofAdd (bornSparseBallRatioCount L D p (r + 1))) := by
  classical
  let B := torusPrefixBall v (r + 1)
  let U := (X ∩ B) ∪ (P ∩ torusPrefixBall v r)
  let T := X \ B
  let A' := bornDefectRows A H y
  have hU : U ⊆ B := bornSparseTruncatedMask_subset X P v r
  have hUpdated : insert v U ⊆ B := bornSparseBall_insert_subset v (r + 1) hU
  have hDis : Disjoint (insert v U) T := Finset.disjoint_left.mpr fun x hx ht ↦
    (Finset.mem_sdiff.mp ht).2 (hUpdated hx)
  have hLocal : ∀ x ∈ insert v U, x ∈ X ∨ (torusGraph L L).edist v x ≤ r := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact Or.inr (by simp)
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · exact Or.inl (Finset.mem_inter.mp hmem).1
    · exact Or.inr (by simpa [torusPrefixBall] using (Finset.mem_inter.mp hmem).2)
  have hSep : ∀ x ∈ insert v U, ∀ z ∈ T, ¬(torusGraph L L).Adj x z := by
    intro x hx z hz
    have ⟨hzX, hzB⟩ := Finset.mem_sdiff.mp hz
    rcases hLocal x hx with hxX | hxB
    · exact not_adj_of_sparse_separation hσ hsep hxX hzX
    · intro hadj
      apply hzB
      have hb : (torusGraph L L).edist v z ≤ (r : ℕ∞) + 1 :=
        ((torusGraph L L).edist_triangle (u := v) (v := x) (w := z)).trans
          (add_le_add hxB (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le)
      simpa [B, torusPrefixBall, Nat.cast_add] using hb
  have hJoin : U ∪ T = X ∪ (P ∩ torusPrefixBall v r) := by
    ext x
    simp only [U, T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [bornSharpSparseTruncatedInsertionArithmetic, run_bornSharpBallRatioArithmetic _ hD]
  change (torusReadout A' v U, _) = (torusReadout A' v (X ∪ (P ∩ torusPrefixBall v r)), _)
  rw [← hJoin, bornTorusReadout_union_separated A' hD v U T hDis hSep hNonzero]

/-- Evaluate the exact full-history normalizer by sweeping the original torus. -/
def bornSharpFullHistoryArithmetic (A : SquareTorusRows L D p)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) : Arithmetic ℝ :=
  torusActivityContraction (bornDefectRows A H y) Finset.univ

/-- At the large-radius cutoff the direct sweep has the same count upper
bound as a single guarded contraction in the sparse sampler. -/
theorem run_bornSharpFullHistoryArithmetic (A : SquareTorusRows L D p)
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ) (hLarge : L / 2 ≤ r + 1) :
    (bornSharpFullHistoryArithmetic A H y).run =
      (partialContraction (bornDefectRows A H y) Finset.univ,
        Multiplicative.ofAdd (bornSparseBallCount L D p (r + 1))) := by
  have hFit : L ≤ 2 * (r + 1) + 3 := by omega
  rw [bornSharpFullHistoryArithmetic, run_torusActivityContraction,
    bornSparseBallCount, min_eq_left hFit]

end PEPSProofs.ReadoutBorn
