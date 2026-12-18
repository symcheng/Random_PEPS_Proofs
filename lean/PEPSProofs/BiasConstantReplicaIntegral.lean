import PEPSProofs.BiasConstantHoleSigns
import PEPSProofs.BiasConstantReplicaCount

/-! Integrate the four-replica network with the original two signed
insertions at holes. The two layers have separate connected supports
before their edge sets are combined. -/

noncomputable section

namespace PEPSProofs.BiasConstant

open SimpleGraph PartialSpin MeasureTheory QICLean.ComplexGaussian
open scoped ComplexConjugate

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : Ports G) (H : Finset V) (r : ℂ)

def localGram (z : ReplicaConfig V) (v : V) (x : Sample ReplicaIndex) : ℂ :=
  if v ∈ H then holeGram r (P.indices z v Prod.fst) (P.indices z v Prod.snd) x
  else replicaGram r Finset.univ (P.indices z v Prod.fst) (P.indices z v Prod.snd) x

theorem localGram_integrable (z : ReplicaConfig V) (v : V) :
    Integrable (localGram P H r z v) (law ReplicaIndex) := by
  unfold localGram
  by_cases hv : v ∈ H <;> simp only [hv, ↓reduceIte]
  · exact holeGram_integrable _ _ _
  · exact replicaGram_integrable _ _ _ _

def localPair (z : ReplicaConfig V) (v : V) (p : Pair4) : ℂ :=
  (if v ∈ H then holeSign p else 1) *
    partialContribution (r * conj r) Finset.univ (P.indices z v Prod.fst) (P.indices z v Prod.snd) p

theorem localGram_moment (z : ReplicaConfig V) (v : V) :
    (∫ x, localGram P H r z v x ∂law ReplicaIndex) = ∑ p, localPair P H r z v p := by
  by_cases hv : v ∈ H <;> simp only [localGram, localPair, hv, ↓reduceIte, one_mul]
  · exact holeGram_moment _ _ _
  · exact replicaGram_moment _ _ _ _

theorem localPair_bound (z : ReplicaConfig V) (v : V) (p : Pair4) :
    ‖localPair P H r z v p‖ ≤ if P.Accepts z v p then (‖r‖ ^ 2) ^ p.1.card else 0 := by
  have hs : ‖if v ∈ H then holeSign p else (1 : ℂ)‖ ≤ 1 := by
    split
    · exact norm_holeSign_le_one _
    · simp
  rw [localPair, norm_mul]
  refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_eq ?_
  simp only [one_mul, partialContribution, Finset.subset_univ, true_and, Ports.Accepts]
  split <;> rename_i h <;> simp [h, norm_pow, sq]

variable [Fintype V] [DecidableRel G.Adj]

theorem localGram_bound [Nontrivial V] {z : ReplicaConfig V} (hz : z ∈ replicaConfigs G) (v : V) :
    ‖∫ x, localGram P H r z v x ∂law ReplicaIndex‖ ≤
      ∑ p : ActivePair, if P.Accepts z v p.val then (‖r‖ ^ 2) ^ p.val.1.card else 0 := by
  rw [localGram_moment, ← Fintype.sum_subtype_add_sum_subtype MeetsBoth]
  have hzero (q : {p : Pair4 // ¬MeetsBoth p}) : localPair P H r z v q.val = 0 := by
    have h := localPair_bound P H r z v q.val
    have hn : ¬P.Accepts z v q.val := fun ha ↦ q.property (ha.meets hz)
    rw [ite_eq_right hn] at h
    exact norm_le_zero_iff.mp h
  simp_rw [hzero, Finset.sum_const_zero, add_zero]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ localPair_bound P H r z v p.val)

def replicaLaw (V : Type*) [Fintype V] : Measure (V → Sample ReplicaIndex) :=
  Measure.pi fun _ ↦ law ReplicaIndex

def fixedConfig (z : ReplicaConfig V) (x : V → Sample ReplicaIndex) : ℂ :=
  ∏ v, localGram P H r z v (x v)

omit [DecidableRel G.Adj] in
theorem fixedConfig_integrable (z : ReplicaConfig V) :
    Integrable (fixedConfig P H r z) (replicaLaw V) := by
  unfold fixedConfig replicaLaw
  apply Integrable.fintype_prod_dep
  exact localGram_integrable P H r z

theorem fixedConfig_bound [Nontrivial V] {z : ReplicaConfig V} (hz : z ∈ replicaConfigs G) :
    ‖∫ x, fixedConfig P H r z x ∂replicaLaw V‖ ≤
      ∑ p : V → ActivePair, replicaCharge P p (‖r‖ ^ 2) z := by
  unfold fixedConfig replicaLaw
  rw [integral_fintype_prod_eq_prod (localGram P H r z), norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun v _ ↦ localGram_bound P H r hz v)).trans_eq ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.prod_ite_zero]
  rfl

/-- Both marked layers are required to span. Each hole contributes its
own signed difference in each layer. -/
def replicaNetwork (x : V → Sample ReplicaIndex) : ℂ :=
  ∑ z ∈ replicaConfigs G, fixedConfig P H r z x

theorem replicaNetwork_integrable :
    Integrable (replicaNetwork P H r) (replicaLaw V) := by
  exact integrable_finsetSum _ fun z _ ↦ fixedConfig_integrable P H r z

/-- The full probabilistic bound on the explicit four-replica sum. -/
theorem replicaNetwork_bound [Nontrivial V] (hr : ‖r‖ ^ 2 ≤ 1 / 1152) :
    ‖∫ x, replicaNetwork P H r x ∂replicaLaw V‖ ≤
      (1 / 1152 : ℝ) ^ Fintype.card V * ∑ F ∈ spanningSets G, model.spinSum F := by
  unfold replicaNetwork
  rw [integral_finsetSum _ (fun z _ ↦ fixedConfig_integrable P H r z)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ hz ↦
    fixedConfig_bound P H r hz).trans (total_charge_le P (sq_nonneg _) hr))

end PEPSProofs.BiasConstant
