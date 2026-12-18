import PEPSProofs.AmplitudeFinitePowersPair
import PEPSProofs.ReadoutWickGraph
import PEPSProofs.ReadoutWickSupportBound

/-! Exact boundary charge for a swap field on two replicas of a finite graph. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

def pairSpin (S : Finset V) (v : V) : Equiv.Perm (Fin 2) :=
  if v ∈ S then Equiv.swap 0 1 else 1

def swapProfile (S : Finset V) : ReplicaOperators G D :=
  fun v ↦ Matrix.of fun i j ↦ if v ∈ S then (1 : Matrix _ _ ℂ) i j.swap else (1 : Matrix _ _ ℂ) i j

def pairLabels : (Edge G → Fin 2 → Fin D) ≃ ReplicaLabels G D :=
  Equiv.piCongrRight fun _ ↦ finTwoArrowEquiv (Fin D)

omit [NeZero D] in
theorem swapProfile_weight (S : Finset V) (v : V) (a b : Edge G → Fin 2 → Fin D) :
    swapProfile S v (replicaAtSite v (pairLabels a)) (replicaAtSite v (pairLabels b)) =
      wickMatchingWeight (fun j (e : IncidentEdge G v) ↦ a e.val j)
        (fun j (e : IncidentEdge G v) ↦ b e.val j) (pairSpin S v) := by
  have hprod (i j : ReplicaIndex G D v) : (1 : Matrix _ _ ℂ) i j =
      (1 : Matrix _ _ ℂ) i.1 j.1 * (1 : Matrix _ _ ℂ) i.2 j.2 := by
    rw [← replicaTensor_one]; rfl
  have hd (i j : SiteIndex G D v) : wickDelta i j = (1 : Matrix _ _ ℂ) i j := by
    simp [wickDelta, Matrix.one_apply, eq_comm]
  by_cases hv : v ∈ S <;>
    simp only [swapProfile, pairSpin, hv, ite_true, ite_false, Matrix.of_apply, hprod,
      wickMatchingWeight, Fin.prod_univ_two, hd] <;> rfl

omit [NeZero D] in
theorem swapProfile_virtual (S : Finset V) :
    replicaContraction (swapProfile (G := G) (D := D) S) = wickGraphVirtualSum G D (pairSpin S) := by
  unfold replicaContraction wickGraphVirtualSum
  symm
  refine Fintype.sum_equiv pairLabels _ _ fun a ↦ Fintype.sum_equiv pairLabels _ _ fun b ↦ ?_
  exact Finset.prod_congr rfl fun v _ ↦ (swapProfile_weight S v a b).symm

omit [Fintype V] [NeZero D] [DecidableRel G.Adj] in
theorem pairSpin_edge (S : Finset V) (a b : V) :
    wickSpinEdgeWeight D (pairSpin S a) (pairSpin S b) =
      if (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) then (D : ℝ)⁻¹ else 1 := by
  have h₀ : wickSpinDistance (1 : Equiv.Perm (Fin 2)) 1 = 0 := by decide +kernel
  have h₁ : wickSpinDistance (Equiv.swap (0 : Fin 2) 1) 1 = 1 := by decide +kernel
  have h₂ : wickSpinDistance (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1) = 0 := by decide +kernel
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [pairSpin, ha, hb, wickSpinEdgeWeight, h₀, h₁, h₂,
      (wickSpinDistance_comm_of_perms _ _).trans h₁]

theorem swapProfile_boundary (S : Finset V) :
    normalizedReplicaContraction (swapProfile (G := G) (D := D) S) =
      (D : ℂ)⁻¹ ^ supportBoundaryCount G S := by
  have h := wickGraphVirtualSum_eq_prod_normalized_weights (G := G) (NeZero.pos D) (pairSpin S)
  rw [Fintype.card_fin, ← pow_mul, Nat.mul_comm, pow_mul] at h
  rw [normalizedReplicaContraction, swapProfile_virtual, h, ← card_wickBoundaryEdges]
  simp only [pairSpin_edge, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one, ← Finset.prod_filter, Finset.prod_const, wickBoundaryEdges]

end PEPSProofs.AmplitudeFinitePowers
