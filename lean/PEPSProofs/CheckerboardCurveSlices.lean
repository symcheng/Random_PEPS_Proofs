import PEPSProofs.CheckerboardCurveGraph
import PEPSProofs.CheckerboardCurveKernel
import PEPSProofs.CheckerboardCurveSpectrum
import PEPSProofs.CheckerboardLocalMoments

/-! The measured singleton with no spectator. Reduce its full local
square to the spectral inequality at a fixed interpolation parameter.
The interpolation, reference tilt, five rows and weighted purity bounds
are applied here, before the orthogonal expansion into child cuts. -/

open MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

def cbCurveHalf {D p : ℕ} (s : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  let A := gaussianGraphRows z
  let R := bornDefectRows A H h
  let d := c.fullDeletion x
  let X := checkerboardInsertion c x hx (activeGram R x)
  let Z := X (d.cutState R B)
  let δ := X (d.cutState R U - d.cutState R B)
  let r := s * cbWardTrace c x hx H U h z + (1 - s) * cbWardTrace c x hx H B h z
  bornTiltWeight A H (U \ d.removed) h / (cbWardReference c x hx U z * r ^ 3) *
    ∑ j, Complex.normSq (Z.trace * checkerboardCoordinate c j δ -
      δ.trace * checkerboardCoordinate c j Z)

theorem cbCurve_half_eq {D p : ℕ} [NeZero D] (hp : 1 < p) (hu : x ∈ U) (hb : x ∈ B)
    (s : ℝ) (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G D p,
      cbCurveKernel (cbWardTrace c x hx H U h z) (cbWardTrace c x hx H B h z) s *
        checkerboardLocalScore D c x hx H U B p cbTotal h z =
          2 * (1 - s) * cbCurveHalf c x hx H U B s h z := by
  filter_upwards [cbWard_trace_positive_rows hp c x hx H U hu h D,
    cbWard_trace_positive_rows hp c x hx H B hb h D] with z ha hb'
  let A := gaussianGraphRows z
  let R := bornDefectRows A H h
  let d := c.fullDeletion x
  let X := checkerboardInsertion c x hx (activeGram R x)
  let Z := X (d.cutState R B)
  let δ := X (d.cutState R U - d.cutState R B)
  have ht : 0 ≤ Z.trace := (checkerboard_active_insertion_psd c x hx R B hb).trace_nonneg
  have he : (cbWardTrace c x hx H B h z : ℂ) = Z.trace :=
    Complex.ext rfl ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp ht).2)
  have h₀ := cbCurve_center ha.1 hb'.1 s (bornTiltWeight A H (U \ d.removed) h)
    (cbWardReference c x hx U z) δ.trace (fun j ↦ checkerboardCoordinate c j δ)
      (fun j ↦ checkerboardCoordinate c j Z)
  rw [he] at h₀
  simp only [checkerboardLocalScore, cbTotal, checkerboardLocalSquares, map_smul, smul_eq_mul]
  exact h₀

def cbCurveLocalCost (s : ℝ) (h : H → Fin 2) (z : gaussianGraphSamples G 6 2) :=
  let hp : (cbWardFull c x hx U z).PosSemidef :=
    checkerboardRootInputCoefficient_posSemidef c x hx _
      ((c.fullDeletion x).cutState_posSemidef (gaussianGraphRows z) U)
  cbCurveCost (‖cbCurvePath c x hx H U B s h z‖ ^ 2) hp

theorem cbCurve_local_cost (s : ℝ) (h : H → Fin 2) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 2, 0 ≤ cbCurveLocalCost c x hx H U B s h z ∧
      cbCurveLocalCost c x hx H U B s h z ≤ cbCurveGraphSeries c x hx H U B s h z := by
  filter_upwards [cbWard_inputs_ae c x hx H U h] with z hz
  exact cbCurve_cost (sq_nonneg _) hz.2.1 hz.2.2.2

/-- Remaining fixed-s comparison, before integrating in s or averaging
either input purity. Both weights still use the same sample. -/
def CheckerboardCurveSlices : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1,
    cbWardMass (gaussianGraphLaw G 6 2) (cbCurveHalf c x hx H U B s) ≤
      cbWardMass (gaussianGraphLaw G 6 2) (fun h z ↦ cbCurveLocalCost c x hx H U B s h z *
        checkerboardInputScore c x hx H U B false h z)

theorem cbCurve_local_of_bound_rows {D p : ℕ} [NeZero D]
    (hp : 1 < p) (hu : x ∈ U) (hb : x ∈ B) {C : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cbWardMass (gaussianGraphLaw G D p) (cbCurveHalf c x hx H U B s) ≤
        C * cbWardMass (gaussianGraphLaw G D p) (checkerboardInputScore c x hx H U B false)) :
    checkerboardLocalMean D c x hx H U B p cbTotal ≤
      C * checkerboardInputMean D c x hx H U B p false := by
  let _ : NeZero p := ⟨by omega⟩
  let a := cbWardTrace (D := D) (p := p) c x hx H U
  let b := cbWardTrace (D := D) (p := p) c x hx H B
  let q := checkerboardLocalScore D c x hx H U B p cbTotal
  let μ := gaussianGraphLaw G D p
  let w := checkerboardInputScore (D := D) (p := p) c x hx H U B false
  have ha (j) : Measurable (a j) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := D) c x hx H U j hu))
  have hb' (j) : Measurable (b j) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := D) c x hx H B j hb))
  have hi (j) : Integrable (q j) μ :=
    (checkerboard_local_total hp c x hx H U B hu hb j).1
  have hraw : cbWardMass μ q ≤ C * cbWardMass μ w := by
    refine cbCurve_mixing hi ha hb' ?_ ?_
    · intro j
      filter_upwards [cbWard_trace_positive_rows hp c x hx H U hu j D,
        cbWard_trace_positive_rows hp c x hx H B hb j D] with z hu' hb''
      exact ⟨hu'.1, hb''.1⟩
    intro s hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h s hs)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)))
    unfold cbWardMass
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun j _ ↦ ?_)
    rw [← integral_const_mul]
    exact integral_congr_ae (cbCurve_half_eq c x hx H U B hp hu hb s j)
  unfold checkerboardLocalMean checkerboardInputMean
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hraw (by positivity)

theorem cbCurve_local_of_bound (hu : x ∈ U) (hb : x ∈ B) {C : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cbWardMass (gaussianGraphLaw G 6 2) (cbCurveHalf c x hx H U B s) ≤
        C * cbWardMass (gaussianGraphLaw G 6 2) (checkerboardInputScore c x hx H U B false)) :
    checkerboardLocalMean 6 c x hx H U B 2 cbTotal ≤
      C * checkerboardInputMean 6 c x hx H U B 2 false := by
  exact cbCurve_local_of_bound_rows c x hx H U B (by decide : 1 < 2) hu hb h

end Graph

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable (c : Cut (torusGraph L L)) (x : TorusVertex L L) (hx : x ∉ c.removed)
  (H U B : Finset (TorusVertex L L))

theorem cbCurve_slice_bound (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    (h : CheckerboardCurveSlices c x hx H U B) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    cbWardMass (gaussianGraphLaw (TG) 6 2) (cbCurveHalf c x hx H U B s) ≤
      5025311 / 4320000 * cbWardMass (gaussianGraphLaw (TG) 6 2)
        (checkerboardInputScore c x hx H U B false) := by
  have hc := cbCurve_graph_bound c x hx H U B hs h3 hU hB hH
  refine (h s hs).trans (le_trans ?_ hc.bound)
  apply Finset.sum_le_sum
  intro j _
  have hw := cbWard_input_nonneg c x hx H U B false j
  have ht := cbCurve_local_cost c x hx H U B s j
  exact integral_mono_of_nonneg (ht.mono fun z hz ↦ mul_nonneg hz.1 (hw z))
    (hc.integrable j) (ht.mono fun z hz ↦ mul_le_mul_of_nonneg_right hz.2 (hw z))

theorem cbCurve_local_mean (hu : x ∈ U) (hb : x ∈ B)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    (h : CheckerboardCurveSlices c x hx H U B) :
    checkerboardLocalMean 6 c x hx H U B 2 cbTotal ≤
      5025311 / 4320000 * checkerboardInputMean 6 c x hx H U B 2 false := by
  exact cbCurve_local_of_bound c x hx H U B hu hb
    (fun _ hs ↦ cbCurve_slice_bound c x hx H U B h3 hU hB hH h hs)

theorem cbCurve_curvature (hu : x ∈ U) (hb : x ∈ B) (hm : x ∈ H)
    (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    (h : CheckerboardCurveSlices c x hx H U B) :
    CheckerboardCurvatureMoment c x hx H U B := by
  unfold CheckerboardCurvatureMoment checkerboardCurvature
  rw [ite_eq_left ⟨decide_eq_true hm, ho, ht⟩, singletonCurvature_prices.2.1]
  push_cast
  exact cbCurve_local_mean c x hx H U B hu hb h3 hU hB hH h

end PEPSProofs.ReadoutBorn
