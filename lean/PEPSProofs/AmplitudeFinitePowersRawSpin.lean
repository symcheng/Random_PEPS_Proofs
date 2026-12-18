import PEPSProofs.AmplitudeFinitePowersDerangement

/-! Two centered Gaussian replicas give an exact boundary weight, including an empty support. -/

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

def mask (A B : Finset V) (v : V) : Finset (Fin 2) :=
  Finset.univ.filter (fun i ↦ if i = 0 then v ∈ A else v ∈ B)

omit [Fintype V] in
theorem mask_self (A : Finset V) : mask A A = copies A 2 := by
  funext v
  by_cases h : v ∈ A <;> simp [mask, copies, h]

theorem two_support (σ : Equiv.Perm (Fin 2)) :
    (σ = 1 ∧ σ.support = ∅) ∨ (σ = Equiv.swap 0 1 ∧ σ.support = Finset.univ) := by
  exact (by decide +kernel : ∀ τ : Equiv.Perm (Fin 2),
    (τ = 1 ∧ τ.support = ∅) ∨ (τ = Equiv.swap 0 1 ∧ τ.support = Finset.univ)) σ

omit [Fintype V] in
theorem masks_match (π : (v : V) → Equiv.Perm (mask A B v))
    (hp : ∀ v, (π v).support = Finset.univ) : A = B := by
  ext v
  have hs := support_ofSubtype_eq_mask _ (hp v)
  have he : (0 : Fin 2) ∈ mask A B v ↔ 1 ∈ mask A B v := by
    rw [← hs]
    rcases two_support (Equiv.Perm.ofSubtype (π v)) with h | h <;> simp [h.2]
  simpa [mask] using he

omit [Fintype V] in
theorem pairSpin_support (A : Finset V) (v : V) :
    (pairSpin A v).support = copies A 2 v := by
  have hs : (Equiv.swap (0 : Fin 2) 1).support = Finset.univ := by decide +kernel
  by_cases hv : v ∈ A <;> simp [pairSpin, copies, hv, hs]

def activeSwap (A : Finset V) (v : V) : Equiv.Perm (copies A 2 v) :=
  (wickPermSupportedEquiv _).symm ⟨pairSpin A v, (pairSpin_support A v).subset⟩

omit [Fintype V] in
theorem activeSwap_ext (A : Finset V) (v : V) :
    Equiv.Perm.ofSubtype (activeSwap A v) = pairSpin A v := by
  exact congrArg Subtype.val ((wickPermSupportedEquiv _).apply_symm_apply
    ⟨pairSpin A v, (pairSpin_support A v).subset⟩)

omit [Fintype V] in
theorem activeSwap_support (A : Finset V) (v : V) :
    (activeSwap A v).support = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  have hi : i.val ∈ (Equiv.Perm.ofSubtype (activeSwap A v)).support := by
    rw [activeSwap_ext, pairSpin_support]
    exact i.property
  rw [Equiv.Perm.mem_support, Equiv.Perm.ofSubtype_apply_coe] at hi
  exact Equiv.Perm.mem_support.mpr (fun he ↦ hi (congrArg Subtype.val he))

omit [Fintype V] in
theorem activeSwap_unique (π : (v : V) → Equiv.Perm (copies A 2 v))
    (hp : ∀ v, (π v).support = Finset.univ) : π = activeSwap A := by
  funext v
  apply (wickPermSupportedEquiv _).injective
  apply Subtype.ext
  change Equiv.Perm.ofSubtype (π v) = Equiv.Perm.ofSubtype (activeSwap A v)
  rw [activeSwap_ext]
  have hs := support_ofSubtype_eq_mask _ (hp v)
  have hinj : ∀ τ σ : Equiv.Perm (Fin 2), τ.support = σ.support → τ = σ := by decide +kernel
  exact hinj _ _ (hs.trans (pairSpin_support A v).symm)

omit [LinearOrder V] in
theorem invalid_mask_zero (y : V → Option (Fin 1)) (m : V → Finset (Fin 2))
    (π : (v : V) → Equiv.Perm (m v)) (h : ¬ ∀ v, (π v).support = Finset.univ) :
    (∏ v, bornSupportReplicaCoefficient (y v) (m v) (π v)) = 0 := by
  push Not at h
  obtain ⟨v, hv⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

omit [NeZero D] in
theorem raw_spin_sum (A B : Finset V) (y : V → Option (Fin 1)) :
    bornSupportSpinSum (G := G) D y (mask A B) =
      if A = B then (D : ℝ)⁻¹ ^ supportBoundaryCount G A else 0 := by
  by_cases he : A = B
  · subst B
    rw [mask_self, ite_eq_left rfl, bornSupportSpinSum, Finset.sum_eq_single_of_mem
      (activeSwap A) (Finset.mem_univ _)]
    · have hc (v : V) :
          bornSupportReplicaCoefficient (y v) (copies A 2 v) (activeSwap A v) = 1 := by
        unfold bornSupportReplicaCoefficient
        rw [ite_eq_left (activeSwap_support A v)]
        cases y v <;> simp [bornSupportRowCount]
      simp only [hc, Finset.prod_const_one, one_mul, activeSwap_ext, pairSpin_edge]
      rw [← Finset.prod_filter, Finset.prod_const, ← card_wickBoundaryEdges]
      rfl
    · intro π _ hn
      rw [invalid_mask_zero _ _ π (fun h ↦ hn (activeSwap_unique π h)), zero_mul]
  · rw [ite_eq_right he, bornSupportSpinSum]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    rw [invalid_mask_zero _ _ π (fun h ↦ he (masks_match π h)), zero_mul]

omit [NeZero D] in
theorem mask_contraction (A B : Finset V) (x : gaussianGraphSamples G D 1) :
    (∏ j, bornSupportReplicaContraction (bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0))
      (mask A B) j) = ((rawCoeff A x * rawCoeff B x : ℝ) : ℂ) := by
  have he : bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0) = gaussianGraphRows x := by
    funext v s
    simp [bornDefectRows]
  rw [Fin.prod_univ_two, he, Complex.ofReal_mul, rawCoeff_eq, rawCoeff_eq]
  unfold bornSupportReplicaContraction
  congr 3 <;> funext v <;> simp [bornSupportReplicaOperator, mask, profile]

theorem raw_covariance (A B : Finset V) :
    Integrable (fun x ↦ rawCoeff A x * rawCoeff B x) (gaussianGraphLaw G D 1) ∧
      (∫ x, rawCoeff A x * rawCoeff B x ∂gaussianGraphLaw G D 1) =
        if A = B then (D : ℝ)⁻¹ ^ supportBoundaryCount G A else 0 := by
  let y : (∅ : Finset V) → Fin 1 := fun _ ↦ 0
  have hi := bornSupportReplicaContractions_integrable (G := G) (D := D) one_ne_zero ∅ y (mask A B)
  have he := bornSupportReplicaContractions_integral (G := G) one_ne_zero (NeZero.pos D) ∅ y (mask A B)
  simp only [y, mask_contraction] at hi he
  rw [integral_complex_ofReal, raw_spin_sum] at he
  exact ⟨hi.re, Complex.ofReal_injective he⟩

end PEPSProofs.AmplitudeFinitePowers
