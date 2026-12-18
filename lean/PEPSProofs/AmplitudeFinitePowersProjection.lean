import PEPSProofs.AmplitudeFinitePowersOrderSix
import PEPSProofs.AmplitudeFinitePowersPair
import PEPSProofs.AmplitudeFinitePowersHigher

/-! Orthogonal projections of unit contractions onto subregions and disjoint families of supports. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {A B S : Finset V} {v : V}

def weightSum (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (T : Finset (Finset V)) :=
  ∑ A ∈ T, ∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw G D 1

omit [NeZero D] in
theorem weightSum_mono {T U : Finset (Finset V)} (h : T ⊆ U) :
    weightSum G D T ≤ weightSum G D U := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)

theorem unit_orthogonal (T : Finset (Finset V)) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (∑ A ∈ T, randomCoeff A x) ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) = weightSum G D T := by
  intro μ f
  have he (x : gaussianGraphSamples G D 1) :
      f x = ∑ A ∈ T, ∑ B ∈ T, randomCoeff A x * randomCoeff B x := by
    rw [show f x = _ from sq _, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hi (A : Finset V) := integrable_finsetSum T fun B _ ↦
    randomCoeff_integrable_mul (G := G) (D := D) A B
  rw [funext he]
  refine ⟨integrable_finsetSum T (fun A _ ↦ hi A), ?_⟩
  rw [integral_finsetSum _ fun A _ ↦ hi A]
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  rw [integral_finsetSum _ fun B _ ↦ randomCoeff_integrable_mul A B,
    Finset.sum_eq_single_of_mem A ha fun B _ hn ↦ randomCoeff_orthogonal hn.symm]
  simp only [sq]

theorem unit_parseval (S : Finset V) :
    (∫ x, unitZ S x ^ 2 ∂gaussianGraphLaw G D 1) = weightSum G D S.powerset := by
  have he (x : gaussianGraphSamples G D 1) :
      unitZ S x = ∑ A ∈ S.powerset, randomCoeff A x := norm_eq_sum_patchCoeff _ S
  simp_rw [he]
  exact (unit_orthogonal S.powerset).2

theorem unit_projection (h : A ⊆ S) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (unitZ S x - unitZ A x) ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      (∫ x, unitZ S x ^ 2 ∂μ) - ∫ x, unitZ A x ^ 2 ∂μ := by
  have ht := Finset.powerset_mono.mpr h
  have he (x : gaussianGraphSamples G D 1) :
      unitZ S x - unitZ A x = ∑ U ∈ S.powerset \ A.powerset, randomCoeff U x := by
    rw [Finset.sum_sdiff_eq_sub ht]
    exact congrArg₂ (· - ·) (norm_eq_sum_patchCoeff _ S) (norm_eq_sum_patchCoeff _ A)
  simp only [he, unit_parseval]
  obtain ⟨hi, hs⟩ := unit_orthogonal (G := G) (D := D) (S.powerset \ A.powerset)
  exact ⟨hi, hs.trans (Finset.sum_sdiff_eq_sub ht)⟩

def occupied (A : Finset V) := A.powerset.erase ∅

theorem unit_centered (A : Finset V) (x : gaussianGraphSamples G D 1) :
    unitZ A x - 1 = ∑ U ∈ occupied A, randomCoeff U x := by
  have h : randomCoeff ∅ x = 1 := by
    simp [randomCoeff, patchCoeff, unitPatchNorm, partialContraction_empty _ (NeZero.ne D)]
  rw [occupied, Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _), h]
  exact congrArg (· - 1) (norm_eq_sum_patchCoeff _ A)

variable {T : Finset (Finset V)}

omit [Fintype V] in
theorem occupied_disjoint (hd : (T : Set (Finset V)).PairwiseDisjoint id) :
    (T : Set (Finset V)).PairwiseDisjoint occupied := by
  intro A ha B hb hn
  refine Finset.disjoint_left.mpr fun U hu hv ↦ ?_
  obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hu
  obtain ⟨x, hx'⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact Finset.disjoint_left.mp (hd ha hb hn) (Finset.mem_powerset.mp hx hx')
    (Finset.mem_powerset.mp (Finset.mem_erase.mp hv).2 hx')

theorem block_variances (hd : (T : Set (Finset V)).PairwiseDisjoint id) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (∑ A ∈ T, (unitZ A x - 1)) ^ 2
    let g := fun x : gaussianGraphSamples G D 1 ↦ ∑ A ∈ T, (unitZ A x - 1) ^ 2
    Integrable f μ ∧ Integrable g μ ∧
      (∫ x, f x ∂μ) = weightSum G D (T.biUnion occupied) ∧
      (∫ x, g x ∂μ) = weightSum G D (T.biUnion occupied) := by
  intro μ f g
  have he (x : gaussianGraphSamples G D 1) :
      f x = (∑ U ∈ T.biUnion occupied, randomCoeff U x) ^ 2 := by
    simp only [f, unit_centered, Finset.sum_biUnion (occupied_disjoint hd)]
  have hi (A : Finset V) : Integrable (fun x ↦ (unitZ A x - 1) ^ 2) μ := by
    simp_rw [unit_centered]
    exact (unit_orthogonal _).1
  rw [funext he]
  obtain ⟨hf, hh⟩ := unit_orthogonal (G := G) (D := D) (T.biUnion occupied)
  refine ⟨hf, integrable_finsetSum T (fun A _ ↦ hi A), hh, ?_⟩
  unfold g weightSum
  rw [integral_finsetSum _ fun A _ ↦ hi A, Finset.sum_biUnion (occupied_disjoint hd)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp_rw [unit_centered]
  exact (unit_orthogonal _).2

def SeparatedBlocks (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (T : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y

theorem SeparatedBlocks.contract (ht : SeparatedBlocks G T) (x : gaussianGraphSamples G D 1) :
    unitZ (T.biUnion id) x = ∏ A ∈ T, unitZ A x := by
  induction T using Finset.induction_on with
  | empty => simp [unitZ, unitPatchNorm, partialContraction_empty _ (NeZero.ne D)]
  | @insert A T ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have he : SeparatedBlocks G T := by
      exact ⟨fun _ hb _ hc ↦ ht.1 (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem hc),
        fun B hb C hc ↦
        ht.2 B (Finset.mem_insert_of_mem hb) C (Finset.mem_insert_of_mem hc)⟩
    rw [← ih he]
    refine unitPatchNorm_union_separated _ (NeZero.ne D) A _ ?_ ?_
    · refine Finset.disjoint_left.mpr fun u hu hv ↦ ?_
      obtain ⟨B, hb, h⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp (ht.1 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hb) (ne_of_mem_of_not_mem hb ha).symm) hu h
    · intro u hu w hw
      obtain ⟨B, hb, h⟩ := Finset.mem_biUnion.mp hw
      exact ht.2 A (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem hb)
        (ne_of_mem_of_not_mem hb ha).symm _ hu _ h

end PEPSProofs.AmplitudeFinitePowers
