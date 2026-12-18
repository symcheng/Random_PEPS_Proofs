import PEPSProofs.CheckerboardSevenBondHolder
import PEPSProofs.CheckerboardJointSampling

/-! From support-wise fourth and conditional inverse moments to the sharp
binary one-step estimate and the fixed and adaptive sampling guarantees. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped ENNReal
open TNLean.PEPS (TorusVertex torusGraph)

variable {D L : ℕ} [NeZero D] [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "halo" => checkerboardSevenFaceHalo (L := L)
local notation "Sample" => gaussianGraphSamples Γ D 2
local notation "μ" => gaussianGraphLaw Γ D 2

def supportCost (D : ℕ) [NeZero D] (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV)
    (K : ℝ≥0∞) : Prop :=
  ∃ M A Z : ℝ≥0∞, fourth D h B S v ≤ M ∧
    ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 h B (B ∩ exterior S) (8 / 3) A ∧
    ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (fun _ ↦ none)
      Finset.univ (exterior S) (8 / 3) Z ∧
    holderBound M A Z ≤ K

theorem support_mean (H : Finset TV) (y : H → Fin 2) (B S : Finset TV) (v : TV)
    (hv : v ∈ S) {K : ℝ≥0∞} (hb : supportCost D (history H y) B S v K) :
    (∫⁻ z, ENNReal.ofReal (contribution (gaussianGraphRows z) H y v B S) ∂μ) ≤ K := by
  obtain ⟨M, A, Z, hm, ha, hz, hk⟩ := hb
  exact (contribution_mean H y B S v hv ha hz).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow hm (by norm_num : 0 ≤ (1 / 4 : ℝ))) le_rfl).trans hk)

theorem measurable_contribution (H : Finset TV) (y : H → Fin 2) (v : TV) (B S : Finset TV) :
    AEMeasurable (fun z ↦ ENNReal.ofReal (contribution (gaussianGraphRows z) H y v B S)) μ := by
  have hm : AEMeasurable _ μ := ((tilt_properties (D := D) H S y).1.mul
    (measurable_integrand (D := D) (history H y) B S v)).aemeasurable
  refine hm.congr ?_
  filter_upwards [CheckerboardDirect.sharp_pos (G := Γ) (NeZero.ne D)] with z hz
  exact (contribution_eq H y v B S z hz).symm

theorem frozen_mean (H : Finset TV) (y : H → Fin 2) (v : TV) (hv : v ∉ H)
    (B : Finset TV) (hvB : v ∈ B) :
    ENNReal.ofReal (2 * ((2 : ℝ) ^ H.card *
      ∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H y v B ∂μ)) ≤
    ∑ S ∈ exteriorRootComponents Γ B v,
      ∫⁻ z, ENNReal.ofReal (contribution (gaussianGraphRows z) H y v B S) ∂μ := by
  have hi := ((checkerboardFrozenHistoryError_integrable (G := Γ)
    (NeZero.ne D) H y v hv B).const_mul ((2 : ℝ) ^ H.card)).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z ↦ mul_nonneg (by norm_num)
      (mul_nonneg (by positivity) (mul_nonneg (bornHistoryMass_nonneg _ _ _ _)
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))))),
    ← lintegral_finsetSum' _ (fun S _ ↦ measurable_contribution H y v B S)]
  refine lintegral_mono_ae ?_
  filter_upwards [CheckerboardDirect.sharp_pos (G := Γ) (NeZero.ne D)] with z hz
  refine (ENNReal.ofReal_le_ofReal (frozen_bound _ H y v hv B hvB hz)).trans_eq ?_
  apply ENNReal.ofReal_sum_of_nonneg
  exact fun _ _ ↦ div_nonneg (mul_nonneg (abs_nonneg _) (mul_pos (hz _ _) (hz _ _)).le)
    (mul_pos (hz _ _) (hz _ _)).le

def costBound (D : ℕ) [NeZero D] (h : TV → Option (Fin 2)) (B : Finset TV) (v : TV)
    (R : ℝ) : Prop :=
  ∃ K : Finset TV → ℝ≥0∞,
    (∀ S ∈ exteriorRootComponents Γ B v, supportCost D h B S v (K S)) ∧
    ∑ S ∈ exteriorRootComponents Γ B v, K S ≤ ENNReal.ofReal (2 * R)

theorem history_mean (H : Finset TV) (y : H → Fin 2) (v : TV) (hv : v ∉ H)
    (B : Finset TV) (hvB : v ∈ B) {R : ℝ} (hR : 0 ≤ R)
    (hb : costBound D (history H y) B v R) :
    (∫ z, checkerboardFrozenHistoryError (gaussianGraphRows z) H y v B ∂μ) ≤
      R / (2 : ℝ) ^ H.card := by
  obtain ⟨K, hc, hs⟩ := hb
  rw [le_div_iff₀ (by positivity), mul_comm, ← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine (frozen_mean H y v hv B hvB).trans (le_trans (Finset.sum_le_sum ?_) hs)
  exact fun S hS ↦ support_mean H y B S v ((mem_exteriorRootComponents Γ B v S).mp hS).1
    (hc S hS)

theorem ball_step (color : Set TV) (r : ℕ) (hr : checkerboardUseBall L r)
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ (H : Finset TV) (y : H → Fin 2) (v : TV), (↑H : Set TV) ⊆ color →
      v ∈ color → v ∉ H → costBound D (history H y) (torusPrefixBall v r) v R) :
    CheckerboardBallStepBound L D 2 color r R := by
  intro H v hH hv hf
  rw [checkerboardBallMask, ite_eq_left hr, integral_finsetSum _ (fun y _ ↦
    checkerboardFrozenHistoryError_integrable (G := Γ) (NeZero.ne D) H y v hf (torusPrefixBall v r))]
  refine le_trans (Finset.sum_le_sum (fun y _ ↦ history_mean H y v hf (torusPrefixBall v r)
    (by simp [torusPrefixBall]) hR (hb H y v hH hv hf))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity)]

/-- Remaining estimates are precisely the support moment bounds and their summable tail.
The same constants work for both fixed-order and stopped adaptive protocols. -/
theorem joint_of_cost [Fact (2 < L)] (hD : 2 ≤ D) (color : Set TV) {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β)
    (hb : ∀ r, checkerboardUseBall L r →
      ∀ (H : Finset TV) (y : H → Fin 2) (v : TV), (↑H : Set TV) ⊆ color →
        v ∈ color → v ∉ H → costBound D (history H y) (torusPrefixBall v r) v
          (C * Real.exp (-β) ^ r)) :
    CheckerboardJointGuarantee L D 2 color C β := by
  apply checkerboard_joint_of_step hD hC hβ
  exact fun r hr ↦ ball_step color r hr (by positivity) (hb r hr)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
