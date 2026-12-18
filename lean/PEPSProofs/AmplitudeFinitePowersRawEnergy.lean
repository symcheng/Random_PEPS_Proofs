import PEPSProofs.AmplitudeFinitePowersRawSpin

/-! Exact second moments for finite sums of centered patches and single-site increments. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]
variable {A B : Finset V}

def partition (U : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  partialContraction (gaussianGraphRows x) U

def energy (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (s : Finset (Finset V)) :=
  ∑ A ∈ s, (D : ℝ)⁻¹ ^ supportBoundaryCount G A

theorem raw_energy (s : Finset (Finset V)) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (∑ A ∈ s, rawCoeff A x) ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) = energy G D s := by
  intro μ f
  have he (x : gaussianGraphSamples G D 1) :
      f x = ∑ A ∈ s, ∑ B ∈ s, rawCoeff A x * rawCoeff B x := by
    rw [show f x = _ from sq _, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hi (A : Finset V) := integrable_finsetSum s
    (fun B _ ↦ (raw_covariance (G := G) (D := D) A B).1)
  rw [funext he]
  refine ⟨integrable_finsetSum s (fun A _ ↦ hi A), ?_⟩
  rw [integral_finsetSum _ fun A _ ↦ hi A]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [integral_finsetSum _ fun B _ ↦ (raw_covariance A B).1]
  simp only [(raw_covariance _ _).2, Finset.sum_ite_eq, hA, ite_true]

theorem difference_energy (h : A ⊆ B) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (partition B x - partition A x) ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) = energy G D (B.powerset \ A.powerset) := by
  have he (x : gaussianGraphSamples G D 1) :
      partition B x - partition A x = ∑ S ∈ B.powerset \ A.powerset, rawCoeff S x := by
    rw [Finset.sum_sdiff_eq_sub (Finset.powerset_mono.mpr h)]
    exact congrArg₂ (· - ·) (norm_eq_sum_patchCoeff _ B) (norm_eq_sum_patchCoeff _ A)
  simp only [he]
  exact raw_energy _

theorem partition_energy (A : Finset V) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ partition A x ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) = energy G D A.powerset := by
  have he (x : gaussianGraphSamples G D 1) :
      partition A x = ∑ S ∈ A.powerset, rawCoeff S x := norm_eq_sum_patchCoeff _ A
  simp only [he]
  exact raw_energy _

theorem partition_variance (A : Finset V) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x : gaussianGraphSamples G D 1 ↦ (partition A x - 1) ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) = energy G D A.powerset - 1 := by
  have h := difference_energy (G := G) (D := D) (Finset.empty_subset A)
  have he (x : gaussianGraphSamples G D 1) : partition ∅ x = 1 :=
    partialContraction_empty _ (NeZero.ne _)
  have h0 : energy G D (∅ : Finset V).powerset = 1 := by
    simp [energy, supportBoundaryCount]
  simp only [he] at h
  rw [show energy G D (A.powerset \ (∅ : Finset V).powerset) = energy G D A.powerset -
    energy G D (∅ : Finset V).powerset from
    Finset.sum_sdiff_eq_sub (Finset.powerset_mono.mpr (Finset.empty_subset A)), h0] at h
  exact h

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem punctured_energy {S : Finset (TorusVertex L L)} {w : TorusVertex L L}
    (hw : w ∉ S) :
    energy (torusGraph L L) D S.powerset - 1 ≤ (2 : ℝ) ^ S.card * (D : ℝ)⁻¹ ^ 2 := by
  let G := torusGraph L L
  let s := S.powerset.erase ∅
  have he : energy G D S.powerset - 1 = energy G D s := by
    unfold energy s
    rw [← Finset.add_sum_erase _ _ (show ∅ ∈ S.powerset by simp)]
    simp [supportBoundaryCount]
  rw [he]
  have hd : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  calc
    _ ≤ ∑ _A ∈ s, (D : ℝ)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun A hA ↦ pow_le_pow_of_le_one (by positivity) hd ?_
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hA
      rw [← twice_halfPerimeter]
      exact Nat.le_mul_of_pos_right 2 (halfPerimeter_pos hw A
        (Finset.mem_powerset.mp hsub) (Finset.nonempty_iff_ne_empty.mpr hne))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset ∅ S.powerset)).trans_eq
        (Finset.card_powerset _)

end PEPSProofs.AmplitudeFinitePowers
