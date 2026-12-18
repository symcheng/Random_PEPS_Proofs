import PEPSProofs.CheckerboardRootQuadratic
import PEPSProofs.FrontierUniformTrace

/-! Reconstruct the root error from the nonempty projections on its four
incoming legs. Each branch is evaluated on the same input with the same
true exterior Born weight. -/

open MeasureTheory Matrix
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs.ReadoutBorn
open FrontierFive (Cut exteriorCut)
open FrontierMatrixSectors (omittedCount)

variable {p : ℕ}
variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {H M : Finset (TorusVertex L L)} {v : TorusVertex L L}

def checkerboardProjectedError (A : SquareTorusRows L D p) (H : Finset TV) (v : TV)
    (M : Finset TV) (c : Cut (TG)) :=
  ∑ h : H → Fin p, bornHistoryMass A H (Finset.univ.erase v) h *
    c.observedErrorAt (bornDefectRows A H h) M Finset.univ

theorem checkerboardRootCavity_eq (A : SquareTorusRows L D p)
    (h : H → Fin p) (v : TV) (M : Finset TV) :
    checkerboardRootCavity A H h v M =
      cavityState (activityOperators (bornDefectRows A H h) M) v := by
  let B := bornDefectRows A H h
  have he : cavityKernel (activityOperators B (M.erase v)) v =
      cavityKernel (activityOperators B M) v := by
    apply cavityKernel_congr_off_root
    intro w hw
    simp [activityOperators, hw]
  unfold checkerboardRootCavity cavityState
  rw [he]

theorem checkerboardCavityError_eq_sum [NeZero D] (A : SquareTorusRows L D p) (H : Finset TV)
    (v : TV) (M : Finset TV) {n : ℕ} (order : Fin n ≃ (exteriorCut (TG) {v}).selected) :
    checkerboardCavityError A H v M =
      ∑ choose : Fin n → Bool, (1 / (D : ℝ)) ^ omittedCount choose *
        checkerboardProjectedError A H v M ((exteriorCut (TG) {v}).maskCut order choose) := by
  have he (h : H → Fin p) : checkerboardRootSquare A H h v M =
      ∑ choose : Fin n → Bool, (1 / (D : ℝ)) ^ omittedCount choose *
        ((exteriorCut (TG) {v}).maskCut order choose).observedErrorAt
          (bornDefectRows A H h) M Finset.univ := by
    rw [checkerboardRootSquare, checkerboardRootCavity_eq, checkerboardRootCavity_eq]
    exact FrontierFive.oneHole_frobenius_sq_eq_mask_sum v order _ M Finset.univ
  simp only [checkerboardCavityError, checkerboardProjectedError, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem checkerboard_observed_empty (B : SquareTorusRows L D p) (M W : Finset TV)
    (c : Cut (TG)) (hc : c.selected = ∅) (hpos : ∀ U, 0 < partialContraction B U) :
    c.observedErrorAt B M W = 0 := by
  let : IsEmpty c.SelectedEdge := ⟨fun e ↦ by
    have he := e.property
    simp [Cut.IsSelected, hc] at he⟩
  have ht (U : Finset TV) : (c.selectedState B U).trace = 1 :=
    c.selectedState_trace B U (Cut.cutGram_trace_ne_zero_of_partialContraction_pos B U (hpos U) c)
  have he : c.selectedState B W = c.selectedState B M := by
    apply Matrix.ext
    intro i j
    have ht' := (ht W).trans (ht M).symm
    rw [Matrix.trace, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_singleton] at ht'
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simpa only [Matrix.diag_apply] using ht'
  simp [Cut.observedErrorAt, he]

theorem checkerboard_empty_projection [NeZero p] (hD : D ≠ 0)
    (H : Finset TV) (v : TV) (M : Finset TV) (c : Cut (TG)) (hc : c.selected = ∅) :
    ∀ᵐ z ∂gaussianGraphLaw (TG) D p,
      checkerboardProjectedError (gaussianGraphRows z) H v M c = 0 := by
  have hp : ∀ᵐ z ∂gaussianGraphLaw (TG) D p, ∀ (h : H → Fin p) U,
      0 < partialContraction (bornDefectRows (gaussianGraphRows z) H h) U :=
    ae_all_iff.mpr fun h ↦ gaussianGraph_bornDefect_ae_pos hD (NeZero.ne p) H h
  filter_upwards [hp] with z hz
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  exact mul_eq_zero_of_right _ (checkerboard_observed_empty _ M Finset.univ c hc (hz h))

theorem checkerboard_nonempty_masks (n : ℕ) (hn : n ≤ 4) :
    (Finset.univ.erase (fun _ : Fin n ↦ false)).card ≤ 15 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  have hh : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hn
  omega

theorem checkerboardCavityError_nonempty [NeZero D] [NeZero p]
    (H : Finset TV) (v : TV) (M : Finset TV)
    {n : ℕ} (order : Fin n ≃ (exteriorCut (TG) {v}).selected) :
    ∀ᵐ z ∂gaussianGraphLaw (TG) D p,
      checkerboardCavityError (gaussianGraphRows z) H v M =
        ∑ choose ∈ Finset.univ.erase (fun _ : Fin n ↦ false),
          (1 / (D : ℝ)) ^ omittedCount choose *
            checkerboardProjectedError (gaussianGraphRows z) H v M
              ((exteriorCut (TG) {v}).maskCut order choose) := by
  let c := exteriorCut (TG) {v}
  let emptyMask := fun _ : Fin n ↦ false
  have he : (c.maskCut order emptyMask).selected = ∅ := by
    change c.maskSelection order emptyMask = ∅
    simp [Cut.maskSelection, emptyMask]
  filter_upwards [checkerboard_empty_projection (p := p) (NeZero.ne D) H v M _ he] with z hz
  rw [checkerboardCavityError_eq_sum _ H v M order]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ emptyMask), hz, mul_zero, add_zero]

variable [Fact (2 < L)] [NeZero D] [NeZero p]

theorem checkerboard_projection_mean (H : Finset TV) (v : TV) (M : Finset TV)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : Cut (TG), c.removed = {v} → c.selected.Nonempty →
      let μ := gaussianGraphLaw (TG) D p
      let E := fun z ↦ checkerboardProjectedError (gaussianGraphRows z) H v M c
      Integrable E μ ∧ (∫ z, E z ∂μ) ≤ B) :
    let μ := gaussianGraphLaw (TG) D p
    let X := fun z ↦ checkerboardCavityError (gaussianGraphRows z) H v M
    Integrable X μ ∧ (∫ z, X z ∂μ) ≤ 15 * B := by
  intro μ X
  let c := exteriorCut (TG) {v}
  let n := c.selected.card
  let order : Fin n ≃ c.selected := (finCongr (Fintype.card_coe c.selected).symm).trans
    (Fintype.equivFin c.selected).symm
  have hn : n ≤ 4 := by
    simpa only [Finset.card_singleton, mul_one] using
      FrontierFive.exteriorCut_card_le (G := TG) torus_degree_four {v}
  let S := Finset.univ.erase (fun _ : Fin n ↦ false)
  let Y (a : Fin n → Bool) (z : gaussianGraphSamples (TG) D p) :=
    (1 / (D : ℝ)) ^ omittedCount a *
      checkerboardProjectedError (gaussianGraphRows z) H v M (c.maskCut order a)
  have hy (a : Fin n → Bool) (ha : a ∈ S) : Integrable (Y a) μ ∧ (∫ z, Y a z ∂μ) ≤ B := by
    have hne : (c.maskCut order a).selected.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Finset.mem_erase.mp ha).1
      exact ⟨(order i).val, (c.maskSelection_mem_iff order a i).mpr (by simpa using hi)⟩
    obtain ⟨hi, hb⟩ := h (c.maskCut order a) rfl hne
    refine ⟨hi.const_mul _, ?_⟩
    have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)
    unfold Y
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    exact mul_le_of_le_one_left hB (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity : (0 : ℝ) < D)).mpr hD))
  have he : X =ᵐ[μ] fun z ↦ ∑ a ∈ S, Y a z := checkerboardCavityError_nonempty H v M order
  have hi := fun a ha ↦ (hy a ha).1
  refine ⟨(integrable_finsetSum S hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum S hi]
  refine (Finset.sum_le_sum fun a ha ↦ (hy a ha).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast checkerboard_nonempty_masks n hn) hB

/-- It suffices to estimate the nonempty actual root projections. The
constant and exponential rate must be uniform in the period and protocol. -/
theorem checkerboard_joint_of_projections (hD : 2 ≤ D) (hp : 1 < p)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) {color : Set TV}
    (h : ∀ r, checkerboardUseBall L r →
      ∀ (H : Finset TV) (v : TV), (↑H : Set TV) ⊆ color → v ∈ color → v ∉ H →
      ∀ c : Cut (TG), c.removed = {v} → c.selected.Nonempty →
        let μ := gaussianGraphLaw (TG) D p
        let E := fun z ↦ checkerboardProjectedError (gaussianGraphRows z) H v (checkerboardBallMask v r) c
        Integrable E μ ∧ (∫ z, E z ∂μ) ≤ C * Real.exp (-β) ^ r) :
    CheckerboardJointGuarantee L D p color
      ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 + (D : ℝ) ^ 4 * (15 * C)) (β / 4) := by
  apply checkerboard_joint_of_cavity hD hp (by positivity : 0 < 15 * C) hβ
  intro r hr H v hH hv hfresh
  rw [mul_assoc]
  exact checkerboard_projection_mean H v _ (by positivity) (h r hr H v hH hv hfresh)

end PEPSProofs.ReadoutBorn
