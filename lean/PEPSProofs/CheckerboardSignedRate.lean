import PEPSProofs.CheckerboardSignedSpectator
import PEPSProofs.CheckerboardMixedPad

/-! The ordinary signed coefficient 373 A/(100 k) and the native input energies. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierHaar CheckerboardStar
open FrontierTracelessBasis (Direction)
open FrontierParseval (readRight)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) {p : ℕ} (h : H → Fin p)
  (z : gaussianGraphSamples G 6 p)

private abbrev Spect (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}

variable (U U' : Spect c x)

theorem cbSigned_gamma_eq {k : ℕ} (hk : 2 < k) :
    readoutGammaSecond k = (inverseSecond k : ℝ) := by
  rw [inverseSecond, readoutGammaSecond, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_natCast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_one, Nat.cast_ofNat]

theorem cbSigned_scalar_energy (hp : 2 ≤ p) :
    let B (S : Spect c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h (by decide : 1 < 6) hp
    let A := B U - B U'
    frobeniusNormSq (partialTraceRight A) =
      checkerboardInputEnergy c x hx (bornDefectRows (gaussianGraphRows z) H h) U'.val U.val false := by
  intro B A
  let T := bornDefectRows (gaussianGraphRows z) H h
  have he : partialTraceRight A = cbWardScalarInput c x hx H U.val U'.val h z := by
    have hB (S : Spect c x) :
        partialTraceRight (checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState T S.val)) =
        partialTraceRight (B S) :=
      checkerboardBorn_freshMarginal_eq_cutState c x hx (gaussianGraphRows z) H h (by decide) hp S
    unfold cbWardScalarInput cbWardDelta
    rw [checkerboardChildMarginal_sub]
    ext i j
    have hS (S) := congrArg (fun M ↦ M i j) (hB S)
    simpa only [A, T, partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
      using congrArg₂ (· - ·) (hS U).symm (hS U').symm
  rw [he]
  simp only [frobeniusNormSq, cbWardScalarInput, cbWardDelta, checkerboardChildMarginal_sub,
    checkerboardChildMarginal_cutState, checkerboardInputEnergy, Bool.false_eq_true, ite_false,
    Cut.contactScalarMass, Matrix.frobenius_norm_sq_eq_sum]
  congr! 6

open scoped Classical in
def cbSigned_projection : ℝ :=
  ∫ Q, let T := checkerboardMixedRotatedChildBornMarginal c x hx H h Q z
       ∑ j : c.OtherSelectedEdge x → Direction 6,
         frobeniusNormSq (readRight (T U - T U') (indexedObservable j))
    ∂checkerboardMixedSpectatorHaarLaw c x H 6 p

theorem cbSigned_projection_energy (hp : 2 ≤ p) :
    let es := checkerboardMixedHaarList c x H (by decide : 1 < 6) hp
    let B (S : Spect c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h (by decide : 1 < 6) hp
    let A := B U - B U'
    (∫ W, ∑ j, frobeniusNormSq (checkerboardSpectatorCoefficient es A W j) ∂boundaryHaar es) =
      cbSigned_projection c x hx H h z U U' := by
  classical
  intro es B A
  let E := checkerboardMixedWickDirection c x hx H (by decide : 1 < 6) hp
  let energy (W : BoundarySample es) := ∑ j, frobeniusNormSq (checkerboardSpectatorCoefficient es A W j)
  have hW := checkerboardMixedHaarAdjointNumbering_measurePreserving c x H (by decide : 1 < 6) hp
  have hm : AEStronglyMeasurable energy (Measure.map
      (checkerboardBoundarySampleInv es ∘ checkerboardMixedHaarNumbering c x H (by decide) hp)
      (checkerboardMixedSpectatorHaarLaw c x H 6 p)) := by
    rw [hW.map_eq]
    exact (checkerboardSpectator_energy_integrable es A).aestronglyMeasurable
  have hi := integral_map hW.aemeasurable hm
  rw [hW.map_eq] at hi
  refine hi.trans (integral_congr_ae ?_)
  filter_upwards with Q
  symm
  simp_rw [checkerboardMixedRotatedBorn_readRight_difference c x hx H h (by decide : 1 < 6) hp]
  exact E.sum_comp (fun j ↦ frobeniusNormSq (checkerboardSpectatorCoefficient es A
    (checkerboardBoundarySampleInv es (checkerboardMixedHaarNumbering c x H (by decide) hp Q)) j))

/-- Actual bath size at the resampled site, before comparing to the two-row tariff. -/
def cbSignedBath (p : ℕ) (m : Bool) (t : ℕ) := if m then 6 ^ t else p * 6 ^ t

def cbSignedHaar (a o : ℕ) : ℝ := (a : ℝ) * 35 ^ o / (((a * 6 ^ o : ℕ) : ℝ) ^ 2 - 1)

theorem cbSigned_bath_le (hp : 2 ≤ p) (m : Bool) (t : ℕ) :
    cbCurveBath m t ≤ cbSignedBath p m t := by
  cases m
  · exact Nat.mul_le_mul_right _ hp
  simp [cbSignedBath, cbCurveBath, physicalRows]

theorem cbSigned_rows_le {m : Bool} {o t : ℕ} (hp : 2 ≤ p) (ho : 0 < o) :
    rows m o t ≤ cbSignedBath p m t * 6 ^ o := by
  rw [← (cbCurve_row_size m ho t).2]
  exact Nat.mul_le_mul_right _ (cbSigned_bath_le hp m t)

theorem cbSigned_haar_nonneg {a o : ℕ} (hn : 2 < a * 6 ^ o) :
    0 ≤ cbSignedHaar a o := by
  have h : (2 : ℝ) < ↑(a * 6 ^ o : ℕ) := by exact_mod_cast hn
  exact div_nonneg (by positivity) (by nlinarith)

theorem cbSigned_factor_le {m : Bool} {o t a : ℕ}
    (ho : 0 < o) (ha : cbCurveBath m t ≤ a) :
    let j := a * 6 ^ o
    cbSignedHaar a o * ((1 - ((j : ℝ) ^ 2)⁻¹) / j) ≤
      cbMixedMatrixFactor m o t / rows m o t := by
  intro j
  have hrow := cbCurve_row_size m ho t
  have hle : rows m o t ≤ j := hrow.2.symm.trans_le (Nat.mul_le_mul_right _ ha)
  have hn : (4 : ℝ) < (j : ℝ) := by exact_mod_cast (hrow.1.trans_eq hrow.2).trans_le hle
  have he : 0 < (j : ℝ) ^ 2 - 1 := by nlinarith
  have hk : 0 < (rows m o t : ℝ) := by
    exact_mod_cast (by decide : 0 < 4).trans (hrow.1.trans_eq hrow.2)
  refine le_trans (le_of_eq ?_) (div_le_div₀ (cbMixed_matrix_nonneg _ _ _)
    (cbMixed_matrix_factor_le ho ha) hk (show (rows m o t : ℝ) ≤ j by exact_mod_cast hle))
  change (a : ℝ) * 35 ^ o / ((j : ℝ) ^ 2 - 1) * _ = 35 ^ o * (a / (j : ℝ) ^ 2) / j
  field_simp

theorem cbSigned_gamma_le {k j : ℕ} (hk : 2 < k) (hj : k ≤ j) :
    readoutGammaSecond j ≤ (inverseSecond k : ℝ) := by
  rw [cbSigned_gamma_eq (hk.trans_le hj)]
  exact cbMixed_inverse_le hk hj

theorem cbSigned_ordinary_rate {m : Bool} {o t : ℕ} (hp : 2 ≤ p) (ho : 0 < o)
    (hne : ¬ (m = true ∧ o = 1 ∧ t = 0))
    {f R u v : ℝ} (hf : f ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let k := rows m o t
    let j := cbSignedBath p m t * 6 ^ o
    let j₀ := cbSignedBath p false t * 6 ^ o
    cbSignedHaar (cbSignedBath p m t) o *
      ((1 - ((j : ℝ) ^ 2)⁻¹) / j * Real.sqrt u * (Real.sqrt v * Real.sqrt f) *
        (373 / 100) * Real.sqrt (readoutGammaSecond j * readoutGammaSecond j₀)) ≤
      373 / (100 * (k : ℝ)) * checkerboardMatrixRate m o t * Real.sqrt (v * (R * u)) := by
  intro k j j₀
  let k₀ := rows false o t
  have h (b : Bool) : 4 < rows b o t := (cbCurve_row_size b ho t).1.trans_eq (cbCurve_row_size b ho t).2
  have hk : 2 < k := (by decide : 2 < 4).trans (h m)
  have hk₀ : 2 < k₀ := (by decide : 2 < 4).trans (h false)
  have hj : k ≤ j := cbSigned_rows_le hp ho
  have hj₀ : k₀ ≤ j₀ := cbSigned_rows_le hp ho
  have hg : readoutGammaSecond j * readoutGammaSecond j₀ ≤
      (inverseSecond k : ℝ) * inverseSecond k₀ := by
    refine mul_le_mul (cbSigned_gamma_le hk hj) (cbSigned_gamma_le hk₀ hj₀) ?_
      (by unfold inverseSecond; positivity)
    rw [cbSigned_gamma_eq (hk₀.trans_le hj₀)]
    unfold inverseSecond
    positivity
  have hf₁ := cbSigned_factor_le ho (cbSigned_bath_le hp m t)
  have hf₂ : 0 ≤ cbMixedMatrixFactor m o t / (k : ℝ) :=
    div_nonneg (cbMixed_matrix_nonneg _ _ _) (by positivity)
  rw [checkerboardMatrixRate, ite_eq_right hne, Real.sqrt_mul hv, Real.sqrt_mul' _ hu,
    ← mul_assoc (cbSignedHaar _ _), ← mul_assoc (cbSignedHaar _ _),
    ← mul_assoc (cbSignedHaar _ _), ← mul_assoc (cbSignedHaar _ _)]
  refine le_trans (b := cbMixedMatrixFactor m o t / k * Real.sqrt u *
    (Real.sqrt v * Real.sqrt R) * (373 / 100) * Real.sqrt ((inverseSecond k : ℝ) * inverseSecond k₀)) ?_ ?_
  · gcongr
  unfold cbMixedMatrixFactor k k₀
  exact le_of_eq (by ring)

theorem cbSigned_graph_rate (hp : 2 ≤ p) (black : V → Bool) (hH : ∀ y ∈ H, black y = true)
    (m : Bool) (ho : 0 < (c.profile x).1)
    (hne : ¬ (m = true ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := rows m o t
    let j := cbSignedBath p m t * 6 ^ o
    let j₀ := cbSignedBath p false t * 6 ^ o
    let es := checkerboardMixedHaarList c x H (by decide : 1 < 6) hp
    let B (S : Spect c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h (by decide : 1 < 6) hp
    let A := B U - B U'
    cbSignedHaar (cbSignedBath p m t) o * (cbSigned_price es j (partialTraceRight A) A * (373 / 100) *
      Real.sqrt (readoutGammaSecond j * readoutGammaSecond j₀)) ≤
    373 / (100 * (k : ℝ)) * checkerboardMatrixRate m o t *
      Real.sqrt (cbSigned_projection c x hx H h z U U' *
        (cbWardSpectatorFactor c black x *
          checkerboardInputEnergy c x hx (bornDefectRows (gaussianGraphRows z) H h) U'.val U.val false)) := by
  intro o t k j j₀ es B A
  have he := cbSigned_scalar_energy c x hx H h z U U' hp
  have hv := cbSigned_projection_energy c x hx H h z U U' hp
  rw [← he, ← hv]
  exact cbSigned_ordinary_rate hp ho hne (cbSigned_spectator_le c x H hp black hH) (sq_nonneg _)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Signed part of fd:eq:checker6signed for the native root and spectator
averages at a fixed exterior. The exceptional measured site uses the
separate Ward estimate. -/
theorem cbSigned_fixed_exterior [NeZero p] (hp : 2 ≤ p) (black : V → Bool) (hH : ∀ y ∈ H, black y = true)
    (m : Bool) (r : Fin p) (ho : 0 < (c.profile x).1)
    (hne : ¬ (m = true ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0))
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := rows m o t
    let μ := (checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x)
    let f := if m then cbSigned_graph_score c x hx H h z U U' (checkerboardSliceSample c x hx r)
      else cbSigned_graph_score c x hx H h z U U' (checkerboardFullSample c x hx)
    Integrable f μ ∧
      cbSignedHaar (cbSignedBath p m t) o * |∫ q, f q ∂μ| ≤
        373 / (100 * (k : ℝ)) * checkerboardMatrixRate m o t *
          Real.sqrt (cbSigned_projection c x hx H h z U U' *
            (cbWardSpectatorFactor c black x *
              checkerboardInputEnergy c x hx (bornDefectRows (gaussianGraphRows z) H h) U'.val U.val false)) := by
  intro o t k μ f
  have hrate := cbSigned_graph_rate c x hx H h z U U' hp black hH m ho hne
  have hk (b : Bool) : 4 < cbSignedBath p b t * 6 ^ o :=
    ((cbCurve_row_size b ho t).1.trans_eq (cbCurve_row_size b ho t).2).trans_le
      (cbSigned_rows_le hp ho)
  have hh := cbSigned_haar_nonneg ((by decide : 2 < 4).trans (hk m))
  cases m
  · obtain ⟨hi, hb⟩ := cbSigned_unmeasured c x hx H h z U U' (by decide) hp hU hU' hU₀ (hk false)
    exact ⟨hi, (mul_le_mul_of_nonneg_left hb hh).trans hrate⟩
  obtain ⟨hi, hb⟩ := cbSigned_measured c x hx H h z U U' (by decide) hp hU hU' hU₀ r (hk true)
  exact ⟨hi, (mul_le_mul_of_nonneg_left hb hh).trans hrate⟩

end PEPSProofs.ReadoutBorn
