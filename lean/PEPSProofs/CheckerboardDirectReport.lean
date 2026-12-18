import PEPSProofs.CheckerboardFrozenHistory
import PEPSProofs.ReadoutConditional
import PEPSProofs.CheckerboardDeletionIdentity
import PEPSProofs.ReadoutDeletionTrivialStep
import PEPSProofs.ReadoutRootActivity

/-! The sharp binary one-step TV is a single outcome error. Its true prefix
weight cancels before taking the exterior bound. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open SequentialSampling (finiteTV normalizedMass)
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

theorem sharp_pos (hD : D ≠ 0) :
    ∀ᵐ z ∂gaussianGraphLaw G D 2, ∀ (h : V → Option (Fin 2)) (U : Finset V),
      0 < contraction (gaussianGraphRows z) 0 h U := by
  refine ae_all_iff.mpr fun h ↦ ?_
  let H := Finset.univ.filter fun w ↦ (h w).isSome
  let y (w : H) := (h w.val).getD 0
  have he : history H y = h := by
    funext w
    cases hw : h w <;> simp [history, H, y, hw]
  rw [← he]
  simp only [contraction_sharp_eq_bornDefect]
  exact gaussianGraph_bornDefect_ae_pos hD (by decide) H y

theorem sharp_weight (A : SiteRows G D 2) (H : Finset V) (y : H → Fin 2)
    (v : V) (hv : v ∉ H) (U : Finset V) (a : Fin 2) :
    checkerboardFrozenWeight A H y v U a =
      contraction A 0 (extendReport (history H y) v a) U := by
  rw [← history_appendHistory, contraction_sharp_eq_bornDefect, checkerboardFrozenWeight]
  congr 1
  funext w b
  by_cases hwv : w = v
  · subst w
    simp [bornDefectRows, appendHistory, hv]
  · by_cases hw : w ∈ H <;> simp [bornDefectRows, appendHistory, hwv, hw]

theorem sharp_normalize (A : SiteRows G D 2) (H : Finset V) (y : H → Fin 2)
    (v : V) (hv : v ∉ H) (U : Finset V) (hU : 0 < contraction A 0 (history H y) U) :
    normalizedMass (checkerboardFrozenWeight A H y v U) =
      conditionalReport A 0 (history H y) U v := by
  have hs := sum_conditionalReport A 0 (history H y) U v (by simp [history, hv])
  simp only [conditionalReport, ite_eq_right hU.ne', ← Finset.sum_div] at hs
  have he := (div_eq_iff (by positivity : 2 * contraction A 0 (history H y) U ≠ 0)).mp hs
  rw [one_mul] at he
  funext a
  simp only [normalizedMass, sharp_weight A H y v hv, he, conditionalReport, ite_eq_right hU.ne']

theorem binary_tv (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    finiteTV (normalizedMass x) (normalizedMass y) =
      |normalizedMass x 0 - normalizedMass y 0| ∧
    finiteTV (normalizedMass x) (normalizedMass y) ≤ 1 := by
  have h := SequentialSampling.sum_normalizedMass x hx
  have k := SequentialSampling.sum_normalizedMass y hy
  rw [Fin.sum_univ_two] at h k
  have he : normalizedMass x 1 - normalizedMass y 1 =
      -(normalizedMass x 0 - normalizedMass y 0) := by linarith
  rw [finiteTV, Fin.sum_univ_two, he, abs_neg, ← two_mul, mul_div_cancel_left₀ _ (by norm_num)]
  refine ⟨rfl, abs_le.mpr ?_⟩
  have x₀ := SequentialSampling.normalizedMass_pos x hx 0
  have x₁ := SequentialSampling.normalizedMass_pos x hx 1
  have y₀ := SequentialSampling.normalizedMass_pos y hy 0
  have y₁ := SequentialSampling.normalizedMass_pos y hy 1
  constructor <;> linarith

theorem frozen_le (A : SiteRows G D 2) (H : Finset V) (y : H → Fin 2)
    (v : V) (hv : v ∉ H) (B : Finset V)
    (hp : ∀ (h : V → Option (Fin 2)) (U : Finset V), 0 < contraction A 0 h U) :
    checkerboardFrozenHistoryError A H y v B ≤ bornHistoryMass A H Finset.univ y ∧
    checkerboardFrozenHistoryError A H y v B = bornHistoryMass A H Finset.univ y *
      |conditionalReport A 0 (history H y) Finset.univ v 0 -
        conditionalReport A 0 (history H y) B v 0| := by
  have hw (U : Finset V) (a : Fin 2) : 0 < checkerboardFrozenWeight A H y v U a := by
    rw [sharp_weight A H y v hv]
    exact hp _ _
  obtain ⟨he, ht⟩ := binary_tv _ _ (hw Finset.univ) (hw B)
  unfold checkerboardFrozenHistoryError
  refine ⟨mul_le_of_le_one_right (bornHistoryMass_nonneg A H Finset.univ y) ht, ?_⟩
  rw [he, sharp_normalize A H y v hv _ (hp _ _), sharp_normalize A H y v hv B (hp _ _)]

theorem frozen_exterior (A : SiteRows G D 2) (hD : D ≠ 0)
    (H : Finset V) (y : H → Fin 2) (v : V) (hv : v ∉ H) (B : Finset V) (hvB : v ∈ B)
    (hp : ∀ (h : V → Option (Fin 2)) (U : Finset V), 0 < contraction A 0 h U) :
    (2 : ℝ) ^ H.card * checkerboardFrozenHistoryError A H y v B ≤
      ∑ S ∈ exteriorRootComponents G B v, sharpExteriorContribution A 0 (history H y) B S v 0 := by
  have hb := resummedActivity_abs_over_denominator_le_sharp A (q := 0) (by norm_num)
    (history H y) B v 0 (by simp [history, hv]) hp
  rw [mul_zero, sub_zero, one_mul] at hb
  refine le_trans ?_ hb
  rw [(frozen_le A H y v hv B hp).2, sharp_binary_weighted_conditionalReport_difference A hD
    H y v 0 B (hp _ _) (hp _ _) (hp _ _),
    contraction_determinant_eq_exterior_sum A (by norm_num) (by norm_num) _ B v hvB 0,
    ← exteriorActivity_eq_resummedActivity A (by norm_num) (by norm_num) hD, exteriorActivity]
  rw [mul_assoc (_ ^ (H.card + 1)), ← div_div, pow_succ (2 : ℝ) H.card, ← div_div _ (2 ^ H.card),
    ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right
    (div_le_self (abs_nonneg _) (by norm_num)) (mul_pos (hp _ _) (hp _ _)).le

theorem power_sum {ι : Type*} (T : Finset ι) (X : ι → ℝ) {s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) :
    ENNReal.ofReal (∑ i ∈ T, X i) ^ s ≤ ∑ i ∈ T, ENNReal.ofReal (X i) ^ s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hs]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_le_rpow ENNReal.ofReal_add_le hs.le).trans
      ((ENNReal.rpow_add_le_add_rpow _ _ hs.le hs₁).trans (add_le_add le_rfl ih))

theorem frozen_fractional (A : SiteRows G D 2) (hD : D ≠ 0)
    (H : Finset V) (y : H → Fin 2) (v : V) (hv : v ∉ H) (B : Finset V) (hvB : v ∈ B)
    (hp : ∀ (h : V → Option (Fin 2)) (U : Finset V), 0 < contraction A 0 h U)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    ENNReal.ofReal ((2 : ℝ) ^ H.card * checkerboardFrozenHistoryError A H y v B) ≤
      ∑ S ∈ exteriorRootComponents G B v,
        ENNReal.ofReal (sharpExteriorContribution A 0 (history H y) B S v 0) ^ s *
          ENNReal.ofReal (bornTiltWeight A H Finset.univ y) ^ (1 - s) := by
  have he := frozen_exterior A hD H y v hv B hvB hp
  have hw := mul_le_mul_of_nonneg_left (frozen_le A H y v hv B hp).1
    (by positivity : 0 ≤ (2 : ℝ) ^ H.card)
  rw [bornHistoryMass, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)] at hw
  rw [← Finset.sum_mul]
  have h := sub_nonneg.mpr hs₁
  refine le_trans ?_ (mul_le_mul' ((ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal he) hs.le).trans
    (power_sum _ _ hs hs₁)) (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hw) h))
  rw [← ENNReal.rpow_add_of_nonneg s (1 - s) hs.le h, add_sub_cancel, ENNReal.rpow_one]

end PEPSProofs.ReadoutBorn.CheckerboardDirect
