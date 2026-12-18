import PEPSProofs.CheckerboardSevenBondRoute
import PEPSProofs.CheckerboardNineEuler
import PEPSProofs.BiasConstantUniformTail
import PEPSProofs.ReadoutDeletionEightShapeSum
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCandidate

/-! Fourteen full-color D=7 laws. The first two use the sharp polygon
radius. The other twelve are specified by log scores to separate the strip
counting argument from the normalized geometric mean. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def lawWeight (i : Fin 14) : ℝ :=
  ![6553272, 822835, 114603, 669099, 177987, 3832, 313206, 27405,
    668410, 538954, 15529, 16492, 49161, 29215] i / 10000000

def PolygonSeriesBound : Prop :=
  Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
    elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000

def polygonMass (u : ℝ) (S : Finset TV) : ℝ :=
  readoutEightPolygonMass (739 / 2000) u (35118 / 1000000) readoutEightTorusEuler S

def polygonLoss (u : ℝ) : ℝ := (739 / 2000) ^ (-4 : ℝ) * u ^ (-2 : ℝ)

def lawSeam (H : ℝ) := max H (max (polygonLoss (4 / 5)) (polygonLoss (9 / 10)))

def envelope (H : ℝ) (l n : ℕ) :=
  contourPrefactor n * (lawSeam H ^ ((l : ℝ)⁻¹)) ^ n

theorem law_weights : (∀ i, 0 ≤ lawWeight i) ∧ ∑ i, lawWeight i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [lawWeight]
  norm_num [lawWeight, Fin.sum_univ_succ]

theorem lawSeam_one {H : ℝ} (hH : 1 ≤ H) : 1 ≤ lawSeam H :=
  hH.trans (le_max_left _ _)

theorem envelope_one {H : ℝ} (hH : 1 ≤ H) (l n : ℕ) : 1 ≤ envelope H l n := by
  unfold envelope contourPrefactor
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))
    (one_le_pow₀ (Real.one_le_rpow (lawSeam_one hH) (by positivity)))

theorem polygon_total (hp : PolygonSeriesBound) (H : ℝ) (v : TV) (n : ℕ) {u : ℝ}
    (hu : u = 4 / 5 ∨ u = 9 / 10) :
    ∑ S : RootedTorusSupport v n, polygonMass u S.val ≤ envelope H L n := by
  have h0 : 0 < u := by rcases hu with h | h <;> norm_num [h]
  have h1 : u ≤ 1 := by rcases hu with h | h <;> norm_num [h]
  have hc : 4 * (35118 / 1000000) / u ≤ 1 := by rcases hu with h | h <;> norm_num [h]
  have hle : polygonLoss u ≤ lawSeam H := by
    apply le_trans _ (le_max_right _ _)
    rcases hu with rfl | rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  obtain ⟨hs, hg⟩ := hp
  have hn : 0 ≤ polygonLoss u := by unfold polygonLoss; positivity
  refine (readoutEight_polygonMass_sum_le v n (by norm_num) (by norm_num) h0 h1 hs hg).trans ?_
  have he : 0 ≤ contourPrefactor n := by unfold contourPrefactor; positivity
  refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow hn hle (by positivity)) n) he

abbrev Strips (l : ℕ) := Fin 12 → Finset (TorusVertex l l) → ℝ

def StripCount (f : Strips L) (H : ℝ) : Prop :=
  ∀ (i : Fin 12) (v : TV) (n : ℕ), 2 ≤ n →
    (∑ S : RootedTorusSupport v n, Real.exp (f i S.val)) ≤ (H ^ ((L : ℝ)⁻¹)) ^ n

def lawScore (f : Strips L) (S : Finset TV) : Fin 14 → ℝ :=
  Fin.cases (Real.log (polygonMass (4 / 5) S))
    (Fin.cases (Real.log (polygonMass (9 / 10) S)) (fun i ↦ f i S))

def lawLog (f : Strips L) (S : Finset TV) : ℝ :=
  ∑ i, lawScore f S i * lawWeight i

theorem law_total (hp : PolygonSeriesBound) {H : ℝ} (hH : 1 ≤ H) {f : Strips L}
    (hf : StripCount f H) (v : TV) (n : ℕ) (hn : 2 ≤ n) (i : Fin 14) :
    (∑ S : RootedTorusSupport v n, Real.exp (lawScore f S.val i)) ≤ envelope H L n := by
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
  · simp only [lawScore, Fin.cases_zero]
    simp_rw [Real.exp_log ((show ∀ S : Finset TV, 0 < polygonMass (4 / 5) S by
      intro S; unfold polygonMass readoutEightPolygonMass; positivity) _)]
    exact polygon_total hp H v n (Or.inl rfl)
  · simp only [lawScore, Fin.cases_succ, Fin.cases_zero]
    simp_rw [Real.exp_log ((show ∀ S : Finset TV, 0 < polygonMass (9 / 10) S by
      intro S; unfold polygonMass readoutEightPolygonMass; positivity) _)]
    exact polygon_total hp H v n (Or.inr rfl)
  · simp only [lawScore, Fin.cases_succ]
    have h₀ := zero_le_one.trans hH
    refine (hf k v n hn).trans ?_
    have hm : H ≤ lawSeam H := le_max_left _ _
    refine (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow h₀ hm (by positivity)) n).trans ?_
    have h₁ := h₀.trans hm
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))

theorem law_mixture_sum (hp : PolygonSeriesBound) {H : ℝ} (hH : 1 ≤ H) {f : Strips L}
    (hf : StripCount f H) (v : TV) (n : ℕ) (hn : 2 ≤ n) :
    (∑ S : RootedTorusSupport v n, Real.exp (lawLog f S.val)) ≤ envelope H L n := by
  have he (S : Finset TV) : Real.exp (lawLog f S) =
      ∏ i, Real.exp (lawScore f S i) ^ lawWeight i := by
    simp only [lawLog, Real.exp_sum, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  simp_rw [he]
  exact sum_geometricMean_le_of_sum_le lawWeight law_weights.1 law_weights.2
    (fun i (S : RootedTorusSupport v n) ↦ Real.exp (lawScore f S.val i))
    (fun _ _ ↦ (Real.exp_pos _).le) (zero_lt_one.trans_le (envelope_one hH L n))
    (law_total hp hH hf v n hn)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
