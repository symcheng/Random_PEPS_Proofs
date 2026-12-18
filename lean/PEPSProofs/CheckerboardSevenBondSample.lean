import PEPSProofs.CheckerboardSevenBondError
import PEPSProofs.ReadoutDeletionNearHalfSupport
import PEPSProofs.BornTiltExterior

/-! Gaussian observables of the marked determinant and the exterior Born tilt. -/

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

theorem measurable_coefficients (w : TV → Fin 2 → ℝ) (v : TV)
    (i : SiteIndex Γ (D ^ 2) v) :
    Measurable (fun z : Sample ↦ coefficients (weightedGram (gaussianGraphRows z) w) v i) := by
  unfold coefficients
  refine Finset.measurable_fun_sum _ fun q _ ↦ measurable_const.mul ?_
  simp only [siteEntry, weightedGram, Matrix.of_apply]
  fun_prop

theorem measurable_factor (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV)
    (a : Fin 2) (w : TV) (i : ReplicaIndex Γ (D ^ 2) w) :
    Measurable (fun z : Sample ↦ factor (readout (gaussianGraphRows z) h)
      (report (gaussianGraphRows z) a) B S v w i) := by
  have hf (j : SiteIndex Γ (D ^ 2) w) :
      Measurable (fun z : Sample ↦ readout (gaussianGraphRows z) h w j) :=
    measurable_coefficients _ _ _
  have hk (j : SiteIndex Γ (D ^ 2) w) :
      Measurable (fun z : Sample ↦ report (gaussianGraphRows z) a w j) :=
    measurable_coefficients _ _ _
  by_cases hr : w = v
  · simp only [factor, hr, ite_true]
    exact ((hk _).mul (hf _)).sub ((hf _).mul (hk _))
  by_cases hw : w ∈ S
  · by_cases hb : w ∈ B
    · simp only [factor, hr, hw, hb, ite_true, ite_false]
      exact ((hf _).mul (hf _)).sub measurable_const
    · simp only [factor, hr, hw, hb, ite_true, ite_false]
      exact ((hf _).mul measurable_const).sub measurable_const
  simp only [factor, hr, hw, ite_false]
  exact measurable_const

theorem measurable_markedActivity (h : TV → Option (Fin 2)) (B S : Finset TV)
    (v : TV) (a : Fin 2) :
    Measurable (fun z : Sample ↦ markedActivity (gaussianGraphRows z) h B S v a) := by
  unfold markedActivity
  refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
  unfold coreWeight
  split
  · exact Finset.measurable_fun_prod _ fun w _ ↦ measurable_factor h B S v a w _
  exact measurable_const

def magnitude (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) (z : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal |(markedActivity (gaussianGraphRows z) h B S v 0).re|

theorem measurable_magnitude (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) :
    Measurable (magnitude (D := D) h B S v) := by
  have hm := measurable_markedActivity (D := D) h B S v 0
  exact (continuous_abs.measurable.comp (Complex.measurable_re.comp hm)).ennreal_ofReal

theorem magnitude_inside (h : TV → Option (Fin 2)) (B S : Finset TV) (v : TV) (hv : v ∈ S)
    (x y : Sample) (he : ∀ w ∈ halo S, x w = y w) :
    magnitude h B S v x = magnitude h B S v y := by
  have hA (w : TV) (hw : w ∈ S) : gaussianGraphRows x w = gaussianGraphRows y w := by
    funext s i
    simp only [gaussianGraphRows, he w (Finset.mem_union_left _ hw)]
  rw [magnitude, magnitude, markedActivity_congr B S v 0 hv hA (fun _ _ ↦ rfl)]

def tilt (H S : Finset TV) (y : H → Fin 2) (z : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H (exterior S) y)

theorem tilt_properties (H S : Finset TV) (y : H → Fin 2) :
    Measurable (tilt (D := D) H S y) ∧
      deletionExteriorWeight (G := Γ) D (halo S) (tilt H S y) ∧
      (∫⁻ z, tilt H S y z ∂μ) = 1 := by
  refine ⟨(measurable_gaussianGraph_bornTiltWeight H _ y).ennreal_ofReal, ?_,
    gaussianGraph_bornTiltWeight_lintegral (NeZero.ne D) (by decide) H (exterior S) y⟩
  have h := gaussianGraph_bornTilt_localize (G := Γ) (NeZero.ne D) (by decide : 1 < 2)
    H (halo S) y (fun i ↦ if i = 0 then exterior S else Finset.univ) 1 (by rfl) (by simp)
  exact fun x x' hx ↦ congrArg ENNReal.ofReal (h.2.2.1 x x' hx)

theorem contribution_eq (H : Finset TV) (y : H → Fin 2) (v : TV) (B S : Finset TV)
    (z : Sample) (hp : ∀ h U, 0 < contraction (gaussianGraphRows z) 0 h U) :
    ENNReal.ofReal (contribution (gaussianGraphRows z) H y v B S) =
      tilt H S y z * (magnitude (history H y) B S v z *
        (deletionForwardRatio 0 (history H y) B (B ∩ exterior S) z *
          deletionForwardRatio 0 (fun _ ↦ none) Finset.univ (exterior S) z)) := by
  have ht : 0 ≤ bornTiltWeight (gaussianGraphRows z) H (exterior S) y := by
    rw [bornTiltWeight, ← contraction_sharp_eq_bornDefect, ← contraction_empty_history _ 0]
    exact (div_pos (hp _ _) (hp _ _)).le
  rw [contribution_ratios _ _ _ _ _ _ hp, ENNReal.ofReal_mul ht,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (div_pos (hp _ _) (hp _ _)).le]
  rfl

end PEPSProofs.ReadoutBorn.CheckerboardSeven
