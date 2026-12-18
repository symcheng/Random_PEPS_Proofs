import PEPSProofs.AmplitudeFinitePowersMixed
import PEPSProofs.AmplitudeFinitePowersJumpEnergy

/-! A nonzero centered Wick term determines its support in each replica. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D k : ℕ} {S : Finset V}

abbrev LocalPerms (a : Supports S k) := (v : V) → Equiv.Perm (siteMask a v)

def liftField (a : Supports S k) (π : LocalPerms a) (v : V) : Equiv.Perm (Fin k) :=
  Equiv.Perm.ofSubtype (π v)

def decode (S : Finset V) (σ : V → Equiv.Perm (Fin k)) : Supports S k :=
  fun j ↦ ⟨S.filter fun v ↦ j ∈ (σ v).support, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

omit [Fintype V] in
theorem liftField_inj (a : Supports S k) : Function.Injective (liftField a) := by
  intro π τ he
  funext v
  apply (wickPermSupportedEquiv _).injective
  apply Subtype.ext
  exact congrFun he v

theorem decode_lift (a : Supports S k) (π : LocalPerms a)
    (hp : ∀ v, (π v).support = Finset.univ) :
    liftField a π ∈ pinned S 1 ∧ decode S (liftField a π) = a := by
  have hs (v : V) : (liftField a π v).support = siteMask a v :=
    support_ofSubtype_eq_mask _ (hp v)
  have ha (j : Fin k) : (a j).val ⊆ S := Finset.mem_powerset.mp (a j).property
  constructor
  · apply mem_pinned.mpr
    intro v hv
    apply Equiv.Perm.support_eq_empty_iff.mp
    rw [hs]
    exact Finset.eq_empty_of_forall_notMem fun j hj ↦ hv (ha j (Finset.mem_filter.mp hj).2)
  · funext j
    apply Subtype.ext
    ext v
    simp only [decode, Finset.mem_filter, hs, siteMask, Finset.mem_univ, true_and]
    exact and_iff_right_of_imp (fun h ↦ ha j h)

def moving (a : Supports S k) : Finset (LocalPerms a) := by
  classical
  exact Finset.univ.filter fun π ↦ ∀ v, (π v).support = Finset.univ

theorem mixed_moving (a : Supports S k) (y : V → Option (Fin 1)) :
    bornSupportSpinSum (G := G) D y (siteMask a) =
      ∑ π ∈ moving a, wickGraphSpinWeight G D (liftField a π) := by
  classical
  unfold bornSupportSpinSum
  rw [moving, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split
  · rename_i h
    have he (v : V) : bornSupportReplicaCoefficient (y v) (siteMask a v) (π v) = 1 := by
      cases hy : y v <;> simp [bornSupportReplicaCoefficient, h, bornSupportRowCount]
    simp only [he, Finset.prod_const_one, one_mul]
    rfl
  · rename_i hn
    obtain ⟨v, hv⟩ := not_forall.mp hn
    have he : bornSupportReplicaCoefficient (y v) (siteMask a v) (π v) = 0 := ite_eq_right hv
    rw [Finset.prod_eq_zero (Finset.mem_univ v) he, zero_mul]

theorem mixed_fiber (a : Supports S k) (y : V → Option (Fin 1)) :
    bornSupportSpinSum (G := G) D y (siteMask a) ≤
      ∑ σ ∈ (pinned S (1 : Equiv.Perm (Fin k))).filter (fun σ ↦ decode S σ = a),
        wickGraphSpinWeight G D σ := by
  classical
  have hs : (moving a).image (liftField a) ⊆
      (pinned S (1 : Equiv.Perm (Fin k))).filter (fun σ ↦ decode S σ = a) := by
    intro σ hσ
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_filter.mpr (decode_lift a π (Finset.mem_filter.mp hπ).2)
  rw [mixed_moving, ← Finset.sum_image (liftField_inj a).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun σ _ _ ↦
    wickGraphSpinWeight_nonneg (Nat.cast_nonneg _) σ

theorem partition_spin [NeZero D] (S : Finset V) (k : ℕ) :
    (∫ x, partition S x ^ k ∂gaussianGraphLaw G D 1) ≤
      ∑ σ ∈ pinned S (1 : Equiv.Perm (Fin k)), wickGraphSpinWeight G D σ := by
  classical
  have hm : ∀ σ ∈ pinned S (1 : Equiv.Perm (Fin k)), decode S σ ∈ Finset.univ :=
    fun _ _ ↦ Finset.mem_univ _
  rw [(partition_moment S k).2, ← Finset.sum_fiberwise_of_maps_to hm]
  exact Finset.sum_le_sum fun a _ ↦ mixed_fiber a _

end PEPSProofs.AmplitudeFinitePowers
