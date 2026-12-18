import PEPSProofs.SignedLocalProductExterior

/-! Reindexing the full PEPS contraction along the tubes in
`app:separatortubes`. We require locality only at the level of individual
vertex factors. The exterior may depend jointly on all boundary labels.

The equivalence `eV` partitions the vertices into the exterior and the tubes.
The other two equivalences act on whole configurations. In `eS` the exterior
physical labels come first, followed by the tube outputs. In `eT` the shared
boundary labels come first, followed by exterior and tube internal labels. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
noncomputable section

variable {t : ℕ} {V K P S T X Y B J I : Type*}
  [Fintype V] [Fintype K] [Fintype P] [Fintype T] [Fintype B] [Fintype J] [Fintype I]

/-- Contract only the bonds internal to each tube, keeping its physical
configuration and its boundary configuration open. -/
def cutTubeMatrix (W : Fin t → P → Y → B → I → ℂ) (i : Fin t) : Matrix Y B ℂ :=
  Matrix.of fun y b ↦ ∑ q, ∏ p, W i p y b q

/-- Exterior amplitude after summing the exterior internal bonds. -/
def cutExterior (F : K → X → (Fin t → B) → J → ℂ) (x : X) (b : Fin t → B) : ℂ :=
  ∑ j, ∏ k, F k x b j

variable (eV : V ≃ K ⊕ (Fin t × P)) (eS : S ≃ X × (Fin t → Y))
  (eT : T ≃ (Fin t → B) × J × (Fin t → I))
  (A : V → S → T → ℂ) (W : Fin t → P → Y → B → I → ℂ)
  (F : K → X → (Fin t → B) → J → ℂ)
  (hW : ∀ σ τ i p, A (eV.symm (.inr (i, p))) σ τ =
    W i p ((eS σ).2 i) ((eT τ).1 i) ((eT τ).2.2 i))
  (hF : ∀ σ τ k, A (eV.symm (.inl k)) σ τ = F k (eS σ).1 (eT τ).1 (eT τ).2.1)

include hW hF

/-- At fixed physical configuration, summing all bond assignments equals
applying the tube matrices to a single joint exterior vector. -/
theorem cutAmplitude_eq_tubeOutput (σ : S) :
    (∑ τ, ∏ v, A v σ τ) =
      tubeOutput (cutTubeMatrix W) (cutExterior F (eS σ).1) (eS σ).2 := by
  rw [← eT.symm.sum_comp, Fintype.sum_prod_type, tubeOutput]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type, cutExterior, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [cutTubeMatrix, Matrix.of_apply, Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← eV.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [hW, hF, Equiv.apply_symm_apply]

/-- Splitting the physical assignments as well gives the exact norm used
in `tubeExteriorNormSq_bounds` for the selected tubes. -/
theorem cutNormSq_eq_tubeExteriorNormSq [Fintype S] [Fintype X] [Fintype Y] :
    (∑ σ, ‖∑ τ, ∏ v, A v σ τ‖ ^ 2) =
      tubeExteriorNormSq (cutTubeMatrix W) (cutExterior F) := by
  simp only [cutAmplitude_eq_tubeOutput eV eS eT A W F hW hF]
  rw [← eS.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, tubeExteriorNormSq]

end

end PEPSProofs.SignedLocalProduct
