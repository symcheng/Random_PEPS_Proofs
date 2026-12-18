import PEPSProofs.AmplitudeFinitePowersJumps

/-! Uncentered Gaussian moments as sums over mixed centered support masks. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D k : ℕ} {S : Finset V}

abbrev Supports (S : Finset V) (k : ℕ) := Fin k → ↥S.powerset

def siteMask (a : Supports S k) (v : V) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ v ∈ (a j).val

theorem partition_power (S : Finset V) (x : gaussianGraphSamples G D 1) (k : ℕ) :
    partition S x ^ k = ∑ a : Supports S k, ∏ j, rawCoeff (a j).val x := by
  have he : partition S x = ∑ A : ↥S.powerset, rawCoeff A.val x := by
    exact (show partition S x = ∑ A ∈ S.powerset, rawCoeff A x from
      norm_eq_sum_patchCoeff _ S).trans (S.powerset.sum_attach (fun A ↦ rawCoeff A x)).symm
  rw [he, ← Fintype.prod_sum (fun (_ : Fin k) (A : ↥S.powerset) ↦ rawCoeff A.val x)]
  simp

theorem mixed_contraction (a : Supports S k) (x : gaussianGraphSamples G D 1) :
    (∏ j, bornSupportReplicaContraction (bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0))
      (siteMask a) j) = ((∏ j, rawCoeff (a j).val x : ℝ) : ℂ) := by
  have he : bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0) = gaussianGraphRows x := by
    funext v s
    simp [bornDefectRows]
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [he, bornSupportReplicaContraction, rawCoeff_eq]
  congr 2
  funext v
  by_cases hv : v ∈ (a j).val <;> simp [bornSupportReplicaOperator, siteMask, hv, profile]

variable [NeZero D]

theorem mixed_support_moment (a : Supports S k) :
    Integrable (fun x ↦ ∏ j, rawCoeff (a j).val x) (gaussianGraphLaw G D 1) ∧
      (∫ x, ∏ j, rawCoeff (a j).val x ∂gaussianGraphLaw G D 1) =
        bornSupportSpinSum (G := G) D (bornSupportOutcome ∅ (fun _ ↦ (0 : Fin 1))) (siteMask a) := by
  let y : (∅ : Finset V) → Fin 1 := fun _ ↦ 0
  have hi := bornSupportReplicaContractions_integrable (G := G) (D := D) one_ne_zero ∅ y (siteMask a)
  have he := bornSupportReplicaContractions_integral (G := G) one_ne_zero (NeZero.pos D) ∅ y (siteMask a)
  simp only [y, mixed_contraction] at hi he
  rw [integral_complex_ofReal] at he
  exact ⟨hi.re, Complex.ofReal_injective he⟩

theorem partition_moment (S : Finset V) (k : ℕ) :
    Integrable (fun x ↦ partition S x ^ k) (gaussianGraphLaw G D 1) ∧
      (∫ x, partition S x ^ k ∂gaussianGraphLaw G D 1) = ∑ a : Supports S k,
        bornSupportSpinSum (G := G) D (bornSupportOutcome ∅ (fun _ ↦ (0 : Fin 1))) (siteMask a) := by
  have hi (a : Supports S k) := (mixed_support_moment (G := G) (D := D) a).1
  simp only [partition_power]
  refine ⟨integrable_finsetSum _ (fun a _ ↦ hi a), ?_⟩
  rw [integral_finsetSum _ (fun a _ ↦ hi a)]
  exact Finset.sum_congr rfl fun a _ ↦ (mixed_support_moment a).2

end PEPSProofs.AmplitudeFinitePowers
