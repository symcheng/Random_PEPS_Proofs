import PEPSProofs.GaugeGroupingEndpointDigitIndices
import PEPSProofs.GaugeGroupingBoundaryCoordinates

/-! General coefficient facts for the endpoint digit embeddings at actual physical sites. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

variable {S : Type*} [Fintype S] {p d : ℕ} [NeZero p]

omit [Fintype S] in
/-- A missing spectator zero gives a zero row in the basis inclusion. -/
theorem endpointDigitEmbedding_zero_of_off {E : Type*} [DecidableEq (S → Fin p)]
    (hp : 2 ≤ p) (digit : E × Fin (Nat.clog p d) ↪ S)
    (σ : S → Fin p) (x : E → Fin d) (s : S)
    (hs : s ∉ Set.range digit) (hσ : σ s ≠ 0) :
    Matrix.basisInclusion (boundaryDigitsSiteEmbedding hp digit) σ x = 0 := by
  rw [Matrix.basisInclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  apply ite_eq_right
  intro h
  apply hσ
  rw [congrFun h s]
  change Function.extend digit (boundaryDigitsEmbedding E hp x) (fun _ ↦ 0) s = 0
  exact Function.extend_apply' _ _ _ hs

omit [Fintype S] in
/-- Reading the designated sites gives the ordinary digit basis inclusion once
the other physical outputs are fixed to zero. -/
theorem endpointDigitEmbedding_readout {E : Type*} [Fintype E] [DecidableEq E]
    [DecidableEq (S → Fin p)] (hp : 2 ≤ p) (digit : E × Fin (Nat.clog p d) ↪ S) (σ : S → Fin p)
    (hσ : ∀ s, s ∉ Set.range digit → σ s = 0) (x : E → Fin d) :
    Matrix.basisInclusion (boundaryDigitsSiteEmbedding hp digit) σ x =
      boundaryDigitsMatrix E hp (σ ∘ digit) x := by
  classical
  rw [boundaryDigitsMatrix, Matrix.basisInclusion, Matrix.basisInclusion, Matrix.submatrix_apply,
    Matrix.submatrix_apply, id_eq, id_eq, Matrix.one_apply, Matrix.one_apply]
  have h : σ = boundaryDigitsSiteEmbedding hp digit x ↔ σ ∘ digit = boundaryDigitsEmbedding E hp x := by
    constructor
    · intro he
      funext ij
      change σ (digit ij) = boundaryDigitsEmbedding E hp x ij
      rw [congrFun he (digit ij)]
      exact boundaryDigitsSiteEmbedding_apply_site hp digit x ij.1 ij.2
    · intro he
      funext s
      by_cases hs : s ∈ Set.range digit
      · obtain ⟨⟨e,j⟩,rfl⟩ := hs
        rw [boundaryDigitsSiteEmbedding_apply_site hp digit x e j]
        exact congrFun he (e,j)
      · rw [hσ s hs]
        symm
        change Function.extend digit (boundaryDigitsEmbedding E hp x) (fun _ ↦ 0) s = 0
        exact Function.extend_apply' _ _ _ hs
  by_cases hs : σ = boundaryDigitsSiteEmbedding hp digit x
  · rw [ite_eq_left hs, ite_eq_left (h.mp hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun he ↦ hs (h.mpr he))]

end PEPSProofs.GaugeGrouping
