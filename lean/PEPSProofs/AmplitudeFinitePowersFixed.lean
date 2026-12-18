import PEPSProofs.AmplitudeFinitePowersOrder
import PEPSProofs.AmplitudeFinitePowersGrading
import PEPSProofs.BornTiltExterior

/-! Fixed-domain cancellation for the corrected partition function on Gaussian samples. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn
open scoped ENNReal

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
open Polynomial

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def patchValues {D : ℕ} (x : Draw L D) : Finset TV → ℝ := fun A ↦ randomCoeff A x

theorem marked_partition (Λ : Finset TV) :
    Marked (L := L) (fun _ x ↦ (hardCore TG Λ halfPerimeter).map
      (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (patchValues x))) := by
  simp only [hardCore, Polynomial.map_sum, Polynomial.map_monomial, familyWeight_patches,
    familyVariables_patches, map_prod, MvPolynomial.eval₂Hom_X']
  apply Marked.sum
  intro A _
  apply Marked.monomial
  exact Decays.prod (F := fun B _ x ↦ patchValues x B) (fun B _ ↦ patch_decays B)

theorem logValue_decays (Z : PatchSeries (Finset TV)) (hw : TracksWeight halfPerimeter Z)
    (h0 : PowerSeries.constantCoeff Z = 1) {h : ℕ} {a : Σ _ : ℕ, Finset TV →₀ ℕ}
    (ha : a ∈ retainedTerms Z h) :
    Decays (L := L) a.1 (fun _ x ↦ logValue Z (patchValues x) a) := by
  have ht := hw.retained h0 ha
  rw [Finsupp.weight_apply, Finsupp.sum] at ht
  simp only [smul_eq_mul] at ht
  simp only [logValue, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  have hs := Decays.prod (s := a.2.support) (w := fun B ↦ a.2 B * halfPerimeter B)
    (F := fun B _ x ↦ patchValues x B ^ a.2 B) (fun B _ ↦ (patch_decays B).pow _)
  simpa only [zero_add, ht] using (Decays.const
    (algebraMap ℚ ℝ ((PowerSeries.coeff a.1 (PowerSeries.logOf Z)).coeff a.2))).mul hs

theorem marked_correction (Z : PatchSeries (Finset TV)) (hw : TracksWeight halfPerimeter Z)
    (h0 : PowerSeries.constantCoeff Z = 1) (h j : ℕ) :
    Marked (L := L) (fun _ x ↦ markedCorrection Z (patchValues x) h j) := by
  unfold markedCorrection
  apply Marked.prod
  intro a ha
  exact (Marked.monomial (logValue_decays Z hw h0 ha)).neg.comp _

def markedError (Λ : Finset TV) (h j : ℕ) : Observable L ℝ[X] := fun _ x ↦
  let P := hardCore TG Λ halfPerimeter
  P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (patchValues x)) *
    markedCorrection P (patchValues x) h j - 1

theorem markedError_decays {Λ : Finset TV} {v : TV} (hv : v ∉ Λ)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) :
    Decays h (L := L) (fun D x ↦ (markedError Λ h j D x).eval 1) := by
  have h0 := hardCore_constant TG Λ halfPerimeter (halfPerimeter_pos hv)
  have hw := marked_correction _ (hardCore_tracksWeight TG Λ halfPerimeter) h0 h j
  have hm : Marked (markedError Λ h j) := by
    unfold markedError
    simpa only [sub_eq_add_neg, map_one] using
      ((marked_partition Λ).mul hw).add (Marked.const 1).neg
  exact hm.evaluate fun D x ↦ markedCorrection_cancels _ _ h0 hh hj

/-- Full half-perimeter correction on a fixed punctured torus. Winding
terms are included here, so this definition alone gives no uniformity in L. -/
def fixedPartition (Λ : Finset TV) (h j : ℕ) : Observable L ℝ := fun _ x ↦
  let Z : PatchSeries (Finset TV) := hardCore TG Λ halfPerimeter
  unitPatchNorm (gaussianGraphRows x) Λ * correctionWeight j (retainedTerms Z h)
    (logValue Z (patchValues x))

theorem fixed_error {Λ : Finset TV} {v : TV} (hv : v ∉ Λ)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) :
    Decays h (L := L) (fun D x ↦ fixedPartition Λ h j D x - 1) := by
  refine (markedError_decays hv hh hj).congr ?_
  intro D _
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := TG) (NeZero.ne D) one_ne_zero ∅ (fun _ ↦ 0)]
    with x hx
  have hid : bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0) = gaussianGraphRows x := by
    funext v a
    simp [bornDefectRows]
  rw [hid] at hx
  have he := hardCore_one (gaussianGraphRows x) (NeZero.ne D) Λ (fun u _ ↦ (hx {u}).ne') halfPerimeter
  simp only [markedError, fixedPartition, eval_sub, eval_mul, eval_one, markedCorrection_one]
  exact congrArg (fun t ↦ t * _ - 1) he

theorem Decays.pow_sub_one {f : Observable L ℝ} {h : ℕ}
    (hf : Decays h (fun D x ↦ f D x - 1)) (m : ℕ) :
    Decays h (fun D x ↦ f D x ^ m - 1) := by
  have h0 : Decays 0 f := by
    simpa only [sub_add_cancel] using (hf.weaken (Nat.zero_le _)).add (Decays.const 1)
  induction m with
  | zero => simp only [pow_zero, sub_self]; exact Decays.zero _
  | succ m ih =>
    have he (D : ℕ) (x : Draw L D) :
        f D x ^ (m + 1) - 1 = (f D x ^ m - 1) * f D x + (f D x - 1) := by ring
    simp_rw [he]
    exact (ih.mul h0).add hf

theorem Decays.mean {f : Observable L ℝ} {h : ℕ} (hf : Decays h f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, [NeZero D] →
      Integrable (f D) (gaussianGraphLaw TG D 1) ∧
      |∫ x, f D x ∂gaussianGraphLaw TG D 1| ≤ C * (D : ℝ)⁻¹ ^ h := by
  obtain ⟨C, hc, hb⟩ := hf.bound 1 le_rfl (by simp)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro D _
  have hu := hb D
  rw [eLpNorm_one_eq_lintegral_enorm (hf.measurable D)] at hu
  have hi : Integrable (f D) (gaussianGraphLaw TG D 1) :=
    ⟨hf.measurable D, hasFiniteIntegral_iff_enorm.mpr
      (hu.trans_lt (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top).lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc]
  exact hu

/-- In particular m = 2 and m = 4. The constant can depend on the fixed domain. -/
theorem fixed_moments {Λ : Finset TV} {v : TV} (hv : v ∉ Λ)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, [NeZero D] →
      Integrable (fun x ↦ fixedPartition Λ h j D x ^ m) (gaussianGraphLaw TG D 1) ∧
      |(∫ x, fixedPartition Λ h j D x ^ m ∂gaussianGraphLaw TG D 1) - 1| ≤ C * (D : ℝ)⁻¹ ^ h := by
  obtain ⟨C, hc, hb⟩ := ((fixed_error hv hh hj).pow_sub_one m).mean
  refine ⟨C, hc, ?_⟩
  intro D _
  obtain ⟨hi, hu⟩ := hb D
  have hf : Integrable (fun x ↦ fixedPartition Λ h j D x ^ m) (gaussianGraphLaw TG D 1) := by
    exact (hi.add (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun x ↦ sub_add_cancel _ _)
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul] at hu
  exact ⟨hf, hu⟩

end PEPSProofs.AmplitudeFinitePowers
