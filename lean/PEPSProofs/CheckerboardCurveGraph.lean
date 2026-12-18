import PEPSProofs.CheckerboardCurveHigher
import PEPSProofs.CheckerboardWardGaussian

/-! Centered singleton price for the actual coupled PEPS inputs.
The comparison mask only changes the state used for the purity.
The Born weight always corresponds to the original region. -/

open MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable (c : Cut (torusGraph L L)) (x : TorusVertex L L) (hx : x ∉ c.removed)
  (H U B : Finset (TorusVertex L L))

set_option maxHeartbeats 800000 in
theorem cbCurve_graph_purity (active : Bool) {T : Finset TV} (hT : c.freshNeighbors x ⊆ T)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    CbCurvePurity (gaussianGraphLaw (TG) 6 2)
      (checkerboardInputScore (D := 6) (p := 2) c x hx H U B false)
      (fun h z ↦ ‖cbWardInput c x hx (cbWardPurityRows H h active z) T‖ ^ 2) := by
  have hm (h : H → Fin 2) : Measurable (fun z : gaussianGraphSamples (TG) 6 2 ↦
      ‖cbWardInput c x hx (cbWardPurityRows (G := TG) H h active z) T‖ ^ 2) := by
    cases active
    · exact measurable_cbWardNorm (measurable_cbWardInput c x hx T)
    · exact measurable_cbWardNorm (measurable_cbWardActive c x hx H T h)
  have hb (h : H → Fin 2) (z : gaussianGraphSamples (TG) 6 2) :=
    cbWard_input_range c x hx (cbWardPurityRows H h active z) T
  have hc := cbWard_profile_bounds c x hx H U B false active hT h3 hU hB hH
  refine cbCurve_purity ?_ hm hb (cbWard_purity_of_components c x hx h3 H U B false _ hm hb hc)
  exact fun h ↦ (checkerboard_input_weighted (D := 6) (by decide : 1 < 2) c x hx H U B false h).1

def cbCurvePath {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (s : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  s • cbWardActive c x hx H U h z + (1 - s) • cbWardActive c x hx H B h z

theorem cbCurve_path_sq {p : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p)
    (z : gaussianGraphSamples (TG) 6 p) :
    ‖cbCurvePath c x hx H U B s h z‖ ^ 2 ≤
      s * ‖cbWardActive c x hx H U h z‖ ^ 2 + (1 - s) * ‖cbWardActive c x hx H B h z‖ ^ 2 := by
  let A := cbWardActive c x hx H U h z
  let C := cbWardActive c x hx H B h z
  have ht := sub_nonneg.mpr hs.2
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (s • A) ((1 - s) • C)) 2
  rw [norm_smul_of_nonneg hs.1, norm_smul_of_nonneg ht] at he
  exact he.trans (by change _ ≤ s * ‖A‖ ^ 2 + (1 - s) * ‖C‖ ^ 2
                     linarith only [mul_nonneg (mul_nonneg hs.1 ht) (sq_nonneg (‖A‖ - ‖C‖))])

theorem measurable_cbCurvePath {p : ℕ} (s : ℝ) (h : H → Fin p) :
    Measurable (cbCurvePath (D := 6) c x hx H U B s h) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact (((measurable_cbWardActive c x hx H U h).eval_matrix (i := i) (j := j)).const_smul s).add
    (((measurable_cbWardActive c x hx H B h).eval_matrix (i := i) (j := j)).const_smul (1 - s))

theorem cbCurve_path_purity {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    CbCurvePurity (gaussianGraphLaw (TG) 6 2)
      (checkerboardInputScore (D := 6) (p := 2) c x hx H U B false)
      (fun h z ↦ ‖cbCurvePath c x hx H U B s h z‖ ^ 2) := by
  have hu := cbCurve_graph_purity c x hx H U B true hU h3 hU hB hH
  have hb := cbCurve_graph_purity c x hx H U B true hB h3 hU hB hH
  exact hu.of_le_mix hb
    (fun h ↦ (checkerboard_input_weighted (by decide : 1 < 2) c x hx H U B false h).1)
    (cbWard_input_nonneg c x hx H U B false) hs
    (fun h ↦ measurable_cbWardNorm (measurable_cbCurvePath c x hx H U B s h))
    fun h z ↦ ⟨sq_nonneg _, cbCurve_path_sq c x hx H U B hs h z⟩

def cbCurveGraphSeries {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (s : ℝ) (h : H → Fin 2) (z : gaussianGraphSamples G 6 2) :=
  cbCurveSeries (‖cbCurvePath c x hx H U B s h z‖ ^ 2) (‖cbWardFull c x hx U z‖ ^ 2)

/-- Uniform in the interpolation parameter, including both endpoints. -/
theorem cbCurve_graph_bound {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    CbCurveBound (gaussianGraphLaw (TG) 6 2)
      (checkerboardInputScore (D := 6) (p := 2) c x hx H U B false)
      (cbCurveGraphSeries c x hx H U B s) (5025311 / 4320000) := by
  exact cbCurve_series_bound (cbCurve_path_purity c x hx H U B hs h3 hU hB hH)
    (cbCurve_graph_purity c x hx H U B false hU h3 hU hB hH)
    (fun h ↦ (checkerboard_input_weighted (by decide : 1 < 2) c x hx H U B false h).1)
    (cbWard_input_nonneg c x hx H U B false)

/-- Higher physical dimension, both choices of spectator readout.
The interpolation may be at either endpoint. The three marginal
estimates come from the same Gaussian graph and the same history. -/
theorem HigherWard.graph_curve {p : ℕ} (hp : 3 ≤ p) (keep : Bool)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    CbCurveBound (gaussianGraphLaw (TG) 6 p)
      (checkerboardInputScore (D := 6) (p := p) c x hx H U B keep)
      (fun h z ↦ cbCurveSeries (‖cbCurvePath c x hx H U B s h z‖ ^ 2)
        (‖cbWardFull c x hx U z‖ ^ 2)) (79 / 72) := by
  have hp' : 1 < p := by omega
  let _ : NeZero p := ⟨by omega⟩
  have hA := HigherWard.gaussian_moments c x hx H U B keep hp true hU h3 hU hB hH
  have hC := HigherWard.gaussian_moments c x hx H U B keep hp true hB h3 hU hB hH
  have hF := HigherWard.gaussian_moments c x hx H U B keep hp false hU h3 hU hB hH
  refine HigherWard.curve_mixed
    (f := fun h z ↦ ‖cbWardActive c x hx H U h z‖ ^ 2)
    (g := fun h z ↦ ‖cbWardActive c x hx H B h z‖ ^ 2)
    (fun h ↦ (checkerboard_input_weighted (D := 6) hp' c x hx H U B keep h).1)
    (cbWard_input_nonneg c x hx H U B keep)
    (fun h ↦ measurable_cbWardNorm (measurable_cbWardActive c x hx H U h))
    (fun h ↦ measurable_cbWardNorm (measurable_cbWardActive c x hx H B h))
    (fun h ↦ measurable_cbWardNorm (measurable_cbCurvePath c x hx H U B s h))
    (fun _ ↦ measurable_cbWardNorm (measurable_cbWardInput c x hx U))
    (fun h z ↦ cbWard_input_range c x hx (bornDefectRows (gaussianGraphRows z) H h) U)
    (fun h z ↦ cbWard_input_range c x hx (bornDefectRows (gaussianGraphRows z) H h) B)
    (fun _ z ↦ cbWard_input_range c x hx (gaussianGraphRows z) U)
    hA.1 hC.1 hF.1 hs ?_
  exact fun h z ↦ ⟨sq_nonneg _, cbCurve_path_sq c x hx H U B hs h z⟩

end PEPSProofs.ReadoutBorn
