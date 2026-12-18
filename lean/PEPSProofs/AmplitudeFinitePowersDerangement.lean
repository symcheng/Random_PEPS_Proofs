import PEPSProofs.AmplitudeFinitePowersBonds
import PEPSProofs.BornTiltSupportSecondMoment

/-! Wick derangements for an arbitrary number of copies of a centered Gaussian patch. -/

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

def copies (A : Finset V) (k : ℕ) (v : V) : Finset (Fin k) := if v ∈ A then Finset.univ else ∅

theorem spin_boundary (A : Finset V) (k : ℕ)
    (π : (v : V) → Equiv.Perm (copies A k v)) (h : ∀ v, (π v).support = Finset.univ) :
    wickGraphSpinWeight G D (fun v ↦ Equiv.Perm.ofSubtype (π v)) ≤
      ((D : ℝ)⁻¹ ^ (k / 2)) ^ supportBoundaryCount G A := by
  let σ (v : V) := Equiv.Perm.ofSubtype (π v)
  have hs (v : V) : (σ v).support = copies A k v := support_ofSubtype_eq_mask _ (h v)
  have hi (v : V) (hv : v ∈ A) : k / 2 ≤ wickSpinLength (σ v) := by
    have hu := twice_wickCycleCount_le_support (σ v)
    simp only [wickSpinLength, hs, copies, hv, ite_true, Finset.card_univ, Fintype.card_fin] at hu ⊢
    omega
  have ho (v : V) (hv : v ∉ A) : σ v = 1 := by
    apply Equiv.Perm.support_eq_empty_iff.mp
    simp [hs, copies, hv]
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast NeZero.one_le
  simpa [wickInteriorWeight, supportEdgeProduct] using
    wickGraphSpinWeight_le_peeled_of_length (G := G) (H := ⊥) bot_le hd A (k / 2) hi ho

theorem copies_card (A : Finset V) (k : ℕ) :
    Fintype.card ((v : V) → Equiv.Perm (copies A k v)) = k.factorial ^ A.card := by
  rw [Fintype.card_pi]
  have he (v : V) : Fintype.card (Equiv.Perm (copies A k v)) =
      if v ∈ A then k.factorial else 1 := by
    rw [Fintype.card_perm, Fintype.card_coe]
    by_cases hv : v ∈ A <;> simp [copies, hv]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const]

theorem spin_sum_bound (A : Finset V) (k : ℕ) (y : V → Option (Fin 1)) :
    bornSupportSpinSum (G := G) D y (copies A k) ≤
      (k.factorial : ℝ) ^ A.card * ((D : ℝ)⁻¹ ^ (k / 2)) ^ supportBoundaryCount G A := by
  rw [← Nat.cast_pow, ← copies_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  by_cases h : ∀ v, (π v).support = Finset.univ
  · have he (v : V) : bornSupportReplicaCoefficient (y v) (copies A k v) (π v) = 1 := by
      cases hy : y v <;> simp [bornSupportReplicaCoefficient, h, bornSupportRowCount]
    simp only [he, Finset.prod_const_one, one_mul]
    exact spin_boundary A k π h
  · push Not at h
    obtain ⟨v, hv⟩ := h
    have he : bornSupportReplicaCoefficient (y v) (copies A k v) (π v) = 0 := by
      exact ite_eq_right hv
    rw [Finset.prod_eq_zero (Finset.mem_univ v) he, zero_mul]
    positivity

def rawCoeff (A : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  patchCoeff (partialContraction (gaussianGraphRows x)) A

omit [NeZero D] in
theorem rawCoeff_eq (A : Finset V) (x : gaussianGraphSamples G D 1) :
    (rawCoeff A x : ℂ) = doubleContraction (profile A (fun v ↦ activeGram (gaussianGraphRows x) v - 1)) /
      (D : ℂ) ^ Fintype.card (Edge G) := by
  let M : SiteOperators G D := fun v ↦ activeGram (gaussianGraphRows x) v - 1
  refine complex_coefficient _ (fun B ↦ doubleContraction (profile B M) /
    (D : ℂ) ^ Fintype.card (Edge G)) ?_ A
  intro B
  have he : activityOperators (gaussianGraphRows x) B = profile B (fun v ↦ M v + 1) := by
    funext v
    simp [profile, M, activityOperators]
  rw [partial_complex, he, profile_expansion, Finset.sum_div]

omit [NeZero D] in
theorem replica_copies (A : Finset V) (x : gaussianGraphSamples G D 1) (k : ℕ) :
    (∏ j, bornSupportReplicaContraction (bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0))
      (copies A k) j) = ((rawCoeff A x ^ k : ℝ) : ℂ) := by
  have he : bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0) = gaussianGraphRows x := by
    funext v s
    simp [bornDefectRows]
  rw [Complex.ofReal_pow]
  refine Eq.trans (b := ∏ _ : Fin k, (rawCoeff A x : ℂ)) ?_ (by simp)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [he, bornSupportReplicaContraction, rawCoeff_eq]
  congr 2
  funext v
  by_cases hv : v ∈ A <;> simp [bornSupportReplicaOperator, copies, hv, profile]

theorem raw_moment (A : Finset V) (k : ℕ) :
    Integrable (fun x ↦ rawCoeff A x ^ k) (gaussianGraphLaw G D 1) ∧
      (∫ x, rawCoeff A x ^ k ∂gaussianGraphLaw G D 1) ≤
        (k.factorial : ℝ) ^ A.card * ((D : ℝ)⁻¹ ^ (k / 2)) ^ supportBoundaryCount G A := by
  let y : (∅ : Finset V) → Fin 1 := fun _ ↦ 0
  have hi := bornSupportReplicaContractions_integrable (G := G) (D := D) one_ne_zero ∅ y (copies A k)
  have he := bornSupportReplicaContractions_integral (G := G) one_ne_zero (NeZero.pos D) ∅ y (copies A k)
  simp only [y, replica_copies] at hi he
  rw [integral_complex_ofReal] at he
  refine ⟨?_, (Complex.ofReal_injective he).le.trans (spin_sum_bound A k _)⟩
  exact hi.re

end PEPSProofs.AmplitudeFinitePowers
