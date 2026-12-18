import PEPSProofs.CheckerboardProjectionMean
import PEPSProofs.CheckerboardFrontierMargin
import PEPSProofs.CheckerboardStarStop

/-! The actual one-hole margins, prices and a uniform estimate at radius zero. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut exteriorCut)
open CheckerboardStar (generalStopPrice weight mixedFactor cutWeightPrices)

variable {p : ℕ}
variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {H M : Finset (TorusVertex L L)} {v : TorusVertex L L}

theorem checkerboardCavityError_integrable [NeZero D] [NeZero p] (hp : 1 < p)
    (H : Finset TV) (v : TV) (M : Finset TV) :
    Integrable (fun z ↦ checkerboardCavityError (gaussianGraphRows z) H v M)
      (gaussianGraphLaw (TG) D p) := by
  let c := exteriorCut (TG) {v}
  let order : Fin c.selected.card ≃ c.selected := (finCongr (Fintype.card_coe c.selected).symm).trans
    (Fintype.equivFin c.selected).symm
  simp_rw [checkerboardCavityError_eq_sum _ H v M order]
  exact integrable_finsetSum _ fun a _ ↦
    (checkerboardProjectedError_integral (NeZero.ne D) hp H v M (c.maskCut order a) rfl).1.const_mul _

theorem checkerboardCavityError_le_four [NeZero D] [NeZero p] (hp : 1 < p)
    (H : Finset TV) (v : TV) (M : Finset TV) :
    (∫ z, checkerboardCavityError (gaussianGraphRows z) H v M ∂gaussianGraphLaw (TG) D p) ≤ 4 := by
  have hpos : ∀ᵐ z ∂gaussianGraphLaw (TG) D p, ∀ (h : H → Fin p) U,
      0 < partialContraction (bornDefectRows (gaussianGraphRows z) H h) U :=
    ae_all_iff.mpr fun h ↦ gaussianGraph_bornDefect_ae_pos (NeZero.ne D) (NeZero.ne p) H h
  refine le_trans (integral_mono_ae (checkerboardCavityError_integrable hp H v M)
    (integrable_const (4 : ℝ)) ?_) (by simp)
  filter_upwards [hpos, gaussianGraph_partialContraction_ae_pos (G := TG) (NeZero.ne D) hp] with z hz hA
  let A := gaussianGraphRows z
  let W := Finset.univ.erase v
  have hnorm (h : H → Fin p) (U : Finset TV) : ‖checkerboardRootCavity A H h v U‖ ≤ 1 := by
    have h₂ : ‖checkerboardRootCavity A H h v U‖ ^ 2 ≤ 1 :=
      FrontierHaar.frobenius_sq_le_one_of_density _ (activity_cavityState_posSemidef _ _ _)
        (activity_cavityState_trace_one _ _ v (Finset.notMem_erase v U) (hz h _).ne')
    nlinarith
  have hbd (h : H → Fin p) : checkerboardRootSquare A H h v M ≤ 4 := by
    have hn := (norm_sub_le _ _).trans (add_le_add (hnorm h Finset.univ) (hnorm h M))
    unfold checkerboardRootSquare Matrix.frobeniusNormSq
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by norm_num)
  refine (Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (hbd h) (bornHistoryMass_nonneg A H W h)).trans_eq ?_
  rw [← Finset.sum_mul, sum_bornHistoryMass A (NeZero.ne p) H W (hA W).ne', one_mul]

variable [Fact (2 < L)]

theorem checkerboard_root_margin (v : TV) (s : ℕ)
    (c : Cut (TG)) (hc : c.removed = {v}) :
    c.FrontierWithin (checkerboardBallMask v (s + 1)) s := by
  intro w hw e he
  have h := c.valid e he
  have hev : e.2 = v := Finset.mem_singleton.mp (hc ▸ h.2.2)
  have hdist := h.1.reachable.dist_triangle_right w
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.1, hev] at hdist
  have hfar := (mask_omitted v (s + 1)).2 w (Finset.mem_compl.mpr hw)
  rw [SimpleGraph.dist_comm] at hfar
  omega

omit [Fact (2 < L)] in
theorem checkerboard_root_all_white (hEven : 2 ∣ L) (phase : ZMod 2)
    (hv : checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (hc : c.removed = {v}) :
    c.blackSelected (checkerboardSevenBlack hEven phase) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨hec, hblack⟩ := Cut.mem_blackSelected.mp he
  obtain ⟨ha, _, hev⟩ := c.valid e hec
  have heq : e.2 = v := Finset.mem_singleton.mp (hc ▸ hev)
  exact checkerboardSevenBlack_adj hEven phase ha (hblack.trans (heq ▸ hv.symm))

theorem checkerboard_weight_unit : ∀ b : Bool, ∀ i j : Fin 4, i.val + 1 + j.val ≤ 4 →
    0 ≤ weight b (i.val + 1) j.val ∧ weight b (i.val + 1) j.val ≤ 1 := by
  decide +kernel

theorem checkerboard_all_white_price (c : Cut (TG)) (black : TV → Bool)
    (hwhite : c.blackSelected black = ∅) :
    (generalStopPrice c black : ℝ) ≤ 1 := by
  suffices generalStopPrice c black ≤ 1 by exact_mod_cast this
  rw [generalStopPrice]
  split
  · norm_num
  rw [hwhite, Finset.card_empty, show mixedFactor 0 = 1 by decide +kernel, one_mul]
  have hweight (y : TV) (hy : y ∈ c.selected.image Prod.fst) :
      0 ≤ weight (black y) (c.profile y).1 (c.profile y).2 ∧
        weight (black y) (c.profile y).1 (c.profile y).2 ≤ 1 := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have hpos : 0 < (c.profile e.1).1 :=
      Finset.card_pos.mpr ⟨e.2, Cut.mem_selectedAt.mpr he⟩
    have hsum := c.profile_fresh_sum e.1
    have hdeg := torus_degree_four e.1
    let i : Fin 4 := ⟨(c.profile e.1).1 - 1, by omega⟩
    let j : Fin 4 := ⟨(c.profile e.1).2, by omega⟩
    have hi : i.val + 1 = (c.profile e.1).1 := by dsimp [i]; omega
    simpa only [hi, j] using checkerboard_weight_unit (black e.1) i j (by dsimp [j]; omega)
  change (∏ y ∈ c.selected.image Prod.fst, weight (black y) (c.profile y).1 (c.profile y).2) ≤ 1
  exact Finset.prod_le_one₀ (fun y hy ↦ (hweight y hy).1) (fun y hy ↦ (hweight y hy).2)

omit [Fact (2 < L)] in
theorem checkerboardCutMean_nonneg [NeZero p] (c : Cut (TG)) (H U B : Finset TV) :
    0 ≤ checkerboardCutMean D c H U B p := by
  unfold checkerboardCutMean
  exact div_nonneg (Finset.sum_nonneg fun h _ ↦ integral_nonneg fun z ↦
    mul_nonneg (bornTiltWeight_nonneg _ _ _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity)

/-- A bound at distance s from the selected edges suffices for radius s+1.
The radius-zero case needs no information about the edge process. -/
theorem checkerboard_joint_of_successor_means [NeZero p] (hD : 2 ≤ D) (hp : 1 < p)
    {C ρ : ℝ} (hC : 4 ≤ C) (hρ : 0 < ρ) (hρ' : ρ < 1) {color : Set TV}
    (h : ∀ s, checkerboardUseBall L (s + 1) →
      ∀ (H : Finset TV) (v : TV), (↑H : Set TV) ⊆ color → v ∈ color → v ∉ H →
      ∀ c : Cut (TG), c.removed = {v} → c.selected.Nonempty →
        checkerboardCutMean D c H Finset.univ (checkerboardBallMask v (s + 1)) p ≤ C * ρ ^ s) :
    CheckerboardJointGuarantee L D p color
      ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 + (D : ℝ) ^ 4 * (15 * (C / ρ)))
      ((-Real.log ρ) / 4) := by
  let : NeZero D := ⟨by omega⟩
  have hCp : 0 < C := by linarith
  apply checkerboard_joint_of_cavity hD hp (by positivity) (neg_pos.mpr (Real.log_neg hρ hρ'))
  intro r hr H v hH hv hfresh
  cases r with
  | zero =>
    refine ⟨checkerboardCavityError_integrable hp H v _, ?_⟩
    refine (checkerboardCavityError_le_four hp H v _).trans ?_
    rw [pow_zero, mul_one]
    have hh : C ≤ C / ρ := (le_div_iff₀ hρ).mpr (mul_le_of_le_one_right hCp.le hρ'.le)
    linarith
  | succ s =>
    rw [neg_neg, Real.exp_log hρ, mul_assoc, pow_succ', ← mul_assoc (C / ρ) ρ, div_mul_cancel₀ _ hρ.ne']
    apply checkerboard_projection_mean H v _ (by positivity)
    intro c hc hne
    obtain ⟨hi, he⟩ := checkerboardProjectedError_integral (NeZero.ne D) hp H v
      (checkerboardBallMask v (s + 1)) c hc
    exact ⟨hi, he.le.trans (h s hr H v hH hv hfresh c hc hne)⟩

omit [Fact (2 < L)] in
theorem checkerboardCutMean_empty [NeZero p] (hD : D ≠ 0) (c : Cut (TG)) (H U B : Finset TV)
    (hc : c.selected = ∅) : checkerboardCutMean D c H U B p = 0 := by
  unfold checkerboardCutMean
  rw [div_eq_mul_inv]
  refine mul_eq_zero_of_left ?_ _
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := TG) hD (NeZero.ne p) H h] with z hz
  exact mul_eq_zero_of_right _ (checkerboard_observed_empty _ B U c hc hz)

end PEPSProofs.ReadoutBorn
