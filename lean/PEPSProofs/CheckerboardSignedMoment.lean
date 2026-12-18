import PEPSProofs.CheckerboardSignedFubini
import PEPSProofs.CheckerboardCurveAllRows

/-! The ordinary signed moment, including cuts with nonempty spectators. -/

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

def cbSigned_pencil (u v s : ℝ) := ∀ t : ℝ, 0 ≤ u * (t * t) - 2 * s * t + v

theorem cbSigned_pencil_of_sqrt {x y s K : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ K)
    (hs : |s| ≤ K * Real.sqrt (x * y)) : cbSigned_pencil (K * x) (K * y) s := by
  intro t
  rw [Real.sqrt_mul hx] at hs
  have he := (le_abs_self (s * t)).trans ((abs_mul s t).le.trans
    (mul_le_mul_of_nonneg_right hs (abs_nonneg t)))
  have hn := mul_nonneg hk (sq_nonneg (Real.sqrt x * |t| - Real.sqrt y))
  rw [sub_sq, mul_pow, sq_abs, Real.sq_sqrt hx, Real.sq_sqrt hy] at hn
  linarith only [he, hn]

theorem cbSigned_integrate_pencil {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v s : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (hs : Integrable s μ)
    (he : ∀ᵐ z ∂μ, cbSigned_pencil (u z) (v z) (s z)) :
    cbSigned_pencil (∫ z, u z ∂μ) (∫ z, v z ∂μ) (∫ z, s z ∂μ) := by
  intro t
  have hd : Integrable (fun z ↦ u z * (t * t) - 2 * s z * t) μ :=
    (hu.mul_const _).sub ((hs.const_mul _).mul_const _)
  rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
    ← integral_sub (hu.mul_const _) ((hs.const_mul _).mul_const _), ← integral_add hd hv]
  exact integral_nonneg_of_ae (he.mono fun z hz ↦ hz t)

theorem cbSigned_history_pencil {I : Type*} [Fintype I] {u v s : I → ℝ} {n K b : ℝ}
    (hn : 0 ≤ n) (he : ∀ i, cbSigned_pencil (K * u i) (K * (b * v i)) (s i)) :
    cbSigned_pencil (K * ((∑ i, u i) / n)) (K * (b * ((∑ i, v i) / n))) ((∑ i, s i) / n) := by
  intro t
  have h := div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ he i t) hn
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
  convert h using 1
  ring

theorem cbSigned_pencil_bound {x y s K : ℝ} (hk : 0 ≤ K)
    (h : cbSigned_pencil (K * x) (K * y) s) :
    -(2 * s) ≤ 2 * K * Real.sqrt (x * y) := by
  have hn (t : ℝ) : 0 ≤ K * x * (t * t) + (-(2 * s)) * t + K * y := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact h t
  have hd := discrim_le_zero hn
  unfold discrim at hd
  have he := Real.le_sqrt_of_sq_le (show (-s) ^ 2 ≤ K ^ 2 * (x * y) by linarith only [hd])
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk] at he
  linarith only [he]

theorem cbSigned_rate_nonneg (m : Bool) {o : ℕ} (ho : 0 < o) (t : ℕ) :
    0 ≤ 373 / (100 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t := by
  apply mul_nonneg (by positivity)
  unfold checkerboardMatrixRate
  split
  · norm_num
  have hk : 4 < rows m o t := (cbCurve_row_size m ho t).1.trans_eq (cbCurve_row_size m ho t).2
  have h₁ : (1 : ℝ) ≤ rows m o t := by exact_mod_cast show 1 ≤ rows m o t by omega
  exact mul_nonneg (mul_nonneg (cbMixed_haar_nonneg m o t)
    (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h₁) |>.trans (by simp))))
    (Real.sqrt_nonneg _)

theorem cbSigned_exterior_pencil (hp : 1 < p) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U.val) (hb : x ∈ U'.val)
    (black : V → Bool) (hH : ∀ y ∈ H, black y = true)
    (ho : 0 < (c.profile x).1)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let K := 373 / (100 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t
    let b := cbWardSpectatorFactor c black x
    ∀ᵐ z ∂gaussianGraphLaw G 6 p, cbSigned_pencil (K * cbSigned_exterior_energy c x hx H h z U U')
      (K * (b * checkerboardInputScore c x hx H U.val U'.val false h z)) (cbSigned_exterior_cross c x hx H h z U U') := by
  let _ : NeZero p := ⟨by omega⟩
  intro m o t K b
  have hi := (cbSigned_joint_integral c x hx H h U U' hp hsel hu hb).1.prod_right_ae
  filter_upwards [hi,
    gaussianGraph_partialContraction_ae_pos (G := G) (by decide : 6 ≠ 0) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (by decide : 6 ≠ 0) (by omega : p ≠ 0) H h]
    with z hz ha hr
  have hP : 0 ≤ cbSigned_exterior_energy c x hx H h z U U' := by
    refine mul_nonneg (bornTiltWeight_nonneg _ _ _ _) (integral_nonneg fun _ ↦ ?_)
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine cbSigned_pencil_of_sqrt hP (mul_nonneg (cbWard_spectator_nonneg c black x)
    (cbWard_input_nonneg c x hx H U.val U'.val false h z)) (cbSigned_rate_nonneg m ho t) ?_
  exact cbSigned_joint_bound c x hx H h z U U' hp black hH ho hne
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ _ (hr U.val) _)
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ _ (hr U'.val) _)
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ _ (ha U.val) _) hz

theorem cbSigned_one_history (hp : 1 < p) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U.val) (hb : x ∈ U'.val)
    (black : V → Bool) (hH : ∀ y ∈ H, black y = true)
    (ho : 0 < (c.profile x).1)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let K := 373 / (100 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t
    let b := cbWardSpectatorFactor c black x
    let μ := gaussianGraphLaw G 6 p
    cbSigned_pencil (K * ∫ z, checkerboardInputScore c x hx H U.val U'.val true h z ∂μ)
      (K * (b * ∫ z, checkerboardInputScore c x hx H U.val U'.val false h z ∂μ))
      (∫ z, checkerboardLocalScore 6 c x hx H U.val U'.val p cbCross h z ∂μ) := by
  let _ : NeZero p := ⟨by omega⟩
  intro m o t K b μ
  obtain ⟨hx₁, ex⟩ := cbSigned_energy_integral c x hx H h U U' hp
  obtain ⟨hs, es⟩ := cbSigned_cross_integral c x hx H h U U' hp hsel hu hb
  have hy := (checkerboard_input_weighted (D := 6) hp c x hx H U.val U'.val false h).1
  have he := cbSigned_integrate_pencil (hx₁.const_mul K) ((hy.const_mul b).const_mul K) hs
    (cbSigned_exterior_pencil c x hx H h U U' hp hsel hu hb black hH ho hne)
  rw [integral_const_mul, integral_const_mul, integral_const_mul, ex, es] at he
  exact he

theorem cbSigned_moment (hdim : 1 < p) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U.val) (hb : x ∈ U'.val)
    (black : V → Bool) (hH : ∀ y ∈ H, black y = true)
    (ho : 0 < (c.profile x).1)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    CheckerboardSignedMoment c black x hx H U.val U'.val p := by
  let m := decide (x ∈ H)
  let o := (c.profile x).1
  let t := (c.profile x).2
  let K := 373 / (100 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t
  have hp := cbSigned_history_pencil (n := (p : ℝ) ^ H.card) (by positivity)
    (fun h ↦ cbSigned_one_history c x hx H h U U' hdim hsel hu hb black hH ho hne)
  have he := cbSigned_pencil_bound (cbSigned_rate_nonneg m ho t) hp
  have hk : 2 * K = 373 / (50 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t := by
    unfold K
    ring
  rw [hk] at he
  simpa only [CheckerboardSignedMoment, checkerboardScalarInput, cbWardSpectatorFactor,
    checkerboardLocalMean, checkerboardInputMean, m, o, t] using he

theorem cbSigned_ward_moments (hp : 1 < p) (black : V → Bool) (B : Finset V)
    (hH : ∀ y ∈ H, black y = true) : CheckerboardWardMoments G black H B p := by
  intro c x hsel hb _ hall _ hx hne _ _
  have hs : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ B := by
    rw [checkerboardSpectatorCut_endpoints]
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
    exact hall e he
  exact cbSigned_moment c x hx H ⟨Finset.univ, Finset.subset_univ _⟩ ⟨B, hs⟩ hp hsel
    (Finset.mem_univ _) hb black hH (c.selectedEndpoints_profile_pos x hsel) hne

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- All fresh-neighbor moment estimates for the six-dimensional qubit torus.
The mixed history is arbitrary among histories supported on black sites. -/
theorem cbSigned_torus_moments (hEven : 2 ∣ L) (phase : ZMod 2) (H B : Finset (TorusVertex L L))
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true) :
    CheckerboardFreshMoments (torusGraph L L) (checkerboardSevenBlack hEven phase) H B := by
  exact cbWard_torus_moments hEven phase H B hH (cbSigned_ward_moments H (by decide : 1 < 2) _ B hH)

/-- The exceptional measured three-input root uses the Ward comparison.
Its mixed charge needs no estimate for the signed term. -/
theorem cbSigned_three_rows (hp : 3 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (H B : Finset (TorusVertex L L))
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (torusGraph L L)) (x : TorusVertex L L) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (hsub : c.freshNeighbors x ⊆ B)
    (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hm : x ∈ H) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0) :
    CheckerboardMixedMoments c (checkerboardSevenBlack hEven phase) x hx H Finset.univ B p := by
  obtain ⟨hM, hS⟩ := HigherWard.measured_three hp hEven phase H B hH c x hx hsel hsub hall hm ho ht
  have he : decide (x ∈ H) = true ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0 :=
    ⟨decide_eq_true hm, ho, ht⟩
  refine ⟨hM.trans (mul_le_mul_of_nonneg_right ?_ (checkerboard_input_nonneg _ _ _ _ _ _ _)),
    hS.trans (mul_le_mul_of_nonneg_right ?_ (checkerboard_scalar_input_nonneg _ _ _ _ _ _ _ p)),
    fun _ hne ↦ (hne he).elim⟩
  · rw [checkerboardMatrixRate, ite_eq_left he]
    norm_num
  rw [checkerboardScalarRate, ite_eq_left he]
  norm_num

/-- All fresh-neighbor moment estimates on the even torus at D = 6.
Each history is a subset of one color. Both local denominators use the same graph draw. -/
theorem cbSigned_torus_moments_rows (hp : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (H B : Finset (TorusVertex L L))
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true) :
    CheckerboardFreshMoments (torusGraph L L) (checkerboardSevenBlack hEven phase) H B p := by
  rcases hp.eq_or_lt with he | h3
  · subst p
    exact cbSigned_torus_moments hEven phase H B hH
  intro c x hsel hb hsub hall hf hx
  have hB : c.selectedEndpoints ⊆ B := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact hall e he
  by_cases hh : x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0
  · exact ⟨fun _ ↦ cbSigned_three_rows h3 hEven phase H B hH c x hx hsel hsub hall hh.1 hh.2.1 hh.2.2,
      fun hs ↦ cbCurve_singleton_rows hp hEven phase H _ B hH c x hx hs (Finset.mem_univ _) hb
        (Finset.subset_univ _) hsub hh.1 hh.2.1 hh.2.2⟩
  refine ⟨fun hs ↦ ?_, fun hs ↦ cbCurve_ordinary_rows c x hx H _ B hp hs
    (c.selectedEndpoints_profile_pos x hsel) hh (Finset.mem_univ _) hb⟩
  exact ⟨cbMixed_matrix_rows c x hx H _ B hp hsel (Finset.mem_univ _) hb hh,
    cbMixed_scalar_rows c x hx H _ B hp _ hsel hH (Finset.subset_univ _) hB hh,
    fun he _ ↦ cbSigned_ward_moments H hp _ B hH c x hsel hb hsub hall hf hh hs he⟩

end PEPSProofs.ReadoutBorn
