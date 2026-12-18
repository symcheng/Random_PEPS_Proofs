import PEPSProofs.CheckerboardSignedRootAverage
import PEPSProofs.CheckerboardReferenceLift

/-! Joint measurability and normalization of the mixed spectator and root samples. -/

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

open scoped Classical

variable {a : ℕ}

abbrev cbSignedMixed (c : Cut G) (x : V) (H : Finset V) (p : ℕ) :=
  (v : (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) →
    checkerboardMixedSpectatorUnitary c x H 6 p v

def cbSigned_draw (g : gaussianGraphSiteSample G 6 p x →
      Sample (Fin (a * 6 ^ (c.profile x).1) × cbWardFresh c x)) (q : cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x) : ℝ :=
  let T := checkerboardMixedRotatedChildBornMarginal c x hx H h q.1 z
  let T₀ := checkerboardMixedRotatedReferenceMarginal c x hx H h q.1 z U
  bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h *
    cbSigned_rect (g q.2) (checkerboardFullSample c x hx q.2) (T U) (T U') T₀
      (fun j : c.OtherSelectedEdge x → Direction 6 ↦ indexedObservable j)

theorem cbSigned_joint_born :
    Measurable (fun p : cbSignedMixed c x H p × gaussianGraphSamples G 6 p ↦
      checkerboardMixedRotatedChildBornMarginal c x hx H h p.1 p.2 U) := by
  have hM := (measurable_pi_apply U).comp (measurable_snd.comp
    (measurable_checkerboardMixedRotatedCavityArrays (D := 6) c x hx H h))
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [checkerboardMixedRotatedChildBornMarginal, checkerboardChildMarginal,
    partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hM)

theorem cbSigned_joint_reference :
    Measurable (fun p : cbSignedMixed c x H p × gaussianGraphSamples G 6 p ↦
      checkerboardMixedRotatedReferenceMarginal c x hx H h p.1 p.2 U) := by
  have hM := (measurable_pi_apply U).comp (measurable_fst.comp
    (measurable_checkerboardMixedRotatedCavityArrays (D := 6) c x hx H h))
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [checkerboardMixedRotatedReferenceMarginal, checkerboardChildMarginal,
    partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hM)

theorem cbSigned_draw_measurable (g : gaussianGraphSiteSample G 6 p x →
      Sample (Fin (a * 6 ^ (c.profile x).1) × cbWardFresh c x)) (hg : Measurable g) :
    Measurable (fun p : gaussianGraphSamples G 6 p × cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x ↦
      cbSigned_draw c x hx H h p.1 U U' g p.2) := by
  let R (p : gaussianGraphSamples G 6 p × cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x) :=
    (p.2.1, p.1)
  have hR : Measurable R := (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hg₀ := (checkerboardFullSample_measurePreserving (D := 6) (p := p) c x hx).measurable
  dsimp only [cbSigned_draw]
  refine Measurable.mul ((measurable_gaussianGraph_bornTiltWeight H _ h).comp measurable_fst) ?_
  apply cbSigned_rect_measurable
  · exact hg.comp measurable_snd.snd
  · exact hg₀.comp measurable_snd.snd
  · have hm := (cbSigned_joint_born c x hx H h U).comp hR
    dsimp only [Function.comp_def, R] at hm
    exact hm
  · have hm := (cbSigned_joint_born c x hx H h U').comp hR
    dsimp only [Function.comp_def, R] at hm
    exact hm
  · have hm := (cbSigned_joint_reference c x hx H h U).comp hR
    dsimp only [Function.comp_def, R] at hm
    exact hm

theorem cbSigned_center_score (hp : 2 ≤ p) [NeZero (a * 6 ^ (c.profile x).1)]
    (g : gaussianGraphSiteSample G 6 p x →
      Sample (Fin (a * 6 ^ (c.profile x).1) × cbWardFresh c x)) (q : cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x) :
    let T := checkerboardMixedRotatedChildBornMarginal c x hx H h q.1 z
    let T₀ := checkerboardMixedRotatedReferenceMarginal c x hx H h q.1 z U
    cbSigned_center (g q.2) (checkerboardFullSample c x hx q.2) (T U) (T U') T₀
      (fun j : c.OtherSelectedEdge x → Direction 6 ↦ indexedObservable j) =
      cbSigned_graph_score c x hx H h z U U' g q := by
  intro T T₀
  have hT := checkerboardMixedRotatedBorn_freshMarginal_eq_unrotated c x hx H h
    (by decide : 1 < 6) hp q.1 z
  have h₀ := checkerboardMixedReference_freshMarginal_eq_unrotated c x hx H h
    (by decide : 1 < 6) hp q.1 z U
  dsimp only [cbSigned_center, cbSigned_graph_score, cbCurveRead]
  simp only [cbCurve_probe, T, T₀, hT, h₀, checkerboardRootInputCoefficient,
    cbSigned_graph_numerator]
  congr! 6

theorem cbSigned_draw_mean (hp : 2 ≤ p) [NeZero (a * 6 ^ (c.profile x).1)]
    (ho : 0 < (c.profile x).1) (hk : 1 < a * 6 ^ (c.profile x).1)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (g : gaussianGraphSiteSample G 6 p x →
      Sample (Fin (a * 6 ^ (c.profile x).1) × cbWardFresh c x)) (hg : Measurable g)
    (hr : ∀ F : Matrix (cbWardFresh c x) (cbWardFresh c x) ℂ,
      ∀ W : unitaryGroup (Fin (a * 6 ^ (c.profile x).1)) ℂ,
        ∃ R : gaussianGraphSiteSample G 6 p x → gaussianGraphSiteSample G 6 p x,
          MeasurePreserving R (gaussianGraphSiteLaw G 6 p x) (gaussianGraphSiteLaw G 6 p x) ∧
          ∀ u, cbCurveRead F (checkerboardFullSample c x hx (R u)) =
            cbCurveRead F (checkerboardFullSample c x hx u) ∧
          ∀ A, deletionRowOutput A (g (R u)) = W.valᴴ * deletionRowOutput A (g u) * W.val)
    (hi : Integrable (cbSigned_draw c x hx H h z U U' g)
      ((checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x))) :
    let o := (c.profile x).1
    let μ := (checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x)
    (∫ q, cbSigned_draw c x hx H h z U U' g q ∂μ) =
      bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h *
        ((a : ℝ) * 35 ^ o / (((a * 6 ^ o : ℕ) : ℝ) ^ 2 - 1)) *
          ∫ q, cbSigned_graph_score c x hx H h z U U' g q ∂μ := by
  intro o μ
  have hm := (cbSigned_draw_measurable c x hx H h U U' g hg).comp
    ((measurable_const (a := z)).prodMk measurable_id)
  let T := fun B (q : cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x) ↦
    checkerboardMixedRotatedChildBornMarginal c x hx H h q.1 z B
  let T₀ := fun (q : cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x) ↦
    checkerboardMixedRotatedReferenceMarginal c x hx H h q.1 z U
  have he (q) := cbSigned_center_score c x hx H h z U U' hp g q
  dsimp only at he
  simp_rw [← he]
  dsimp only [Function.comp_def, id_eq] at hm
  refine cbSigned_root_average (Ω := cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x)
    (μ := μ) (f := cbSigned_draw c x hx H h z U U' g)
    (w := bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h) ho hk
    (fun q ↦ g q.2) (fun q ↦ checkerboardFullSample c x hx q.2)
    (T U) (T U') T₀ (fun j : c.OtherSelectedEdge x → Direction 6 ↦ indexedObservable j)
    (fun q ↦ (cbSigned_rotated_density c x hx H h z U (by decide : 1 < 6) hp hU q.1).1)
    (fun q ↦ (cbSigned_rotated_density c x hx H h z U' (by decide : 1 < 6) hp hU' q.1).1)
    (fun j ↦ indexedObservable_isHermitian j) hm hi (fun _ ↦ rfl) ?_
  intro W
  obtain ⟨R, hR, hh⟩ := hr (partialTraceRight (checkerboardChildMarginal c x hx
    ((c.fullDeletion x).cutState (gaussianGraphRows z) U.val))) W
  refine ⟨Prod.map id R, (MeasurePreserving.id _).prod hR, fun q ↦
    ⟨rfl, rfl, rfl, ?_, (hh q.2).2⟩⟩
  dsimp only [T₀, Prod.map]
  rw [checkerboardMixedReference_freshMarginal_eq_unrotated c x hx H h (by decide : 1 < 6) hp]
  exact (hh q.2).1

theorem cbSigned_haar_eq {m : Bool} {o t : ℕ} (ho : 0 < o) (he : a = cbCurveBath m t) :
    (a : ℝ) * 35 ^ o / (((a * 6 ^ o : ℕ) : ℝ) ^ 2 - 1) = (haar m o t : ℝ) := by
  obtain ⟨hk, hr⟩ := cbCurve_row_size m ho t
  rw [he, hr, haar, ite_eq_right ho.ne']
  have hn : 1 ≤ rows m o t ^ 2 := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub hn]
  simp only [cbCurveBath, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

def cbSigned_joint (q : cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x) : ℝ :=
  if hm : x ∈ H then cbSigned_draw c x hx H h z U U' (checkerboardSliceSample c x hx (h ⟨x, hm⟩)) q
  else cbSigned_draw c x hx H h z U U' (checkerboardFullSample c x hx) q

theorem cbSigned_joint_measurable :
    Measurable (fun p : gaussianGraphSamples G 6 p × cbSignedMixed c x H p × gaussianGraphSiteSample G 6 p x ↦
      cbSigned_joint c x hx H h p.1 U U' p.2) := by
  by_cases hm : x ∈ H
  · simp only [cbSigned_joint, dite_eq_left hm]
    exact cbSigned_draw_measurable c x hx H h U U' _
      (checkerboardSliceSample_measurePreserving c x hx _).measurable
  · simp only [cbSigned_joint, dite_eq_right hm]
    exact cbSigned_draw_measurable c x hx H h U U' _
      (checkerboardFullSample_measurePreserving c x hx).measurable

theorem cbSigned_joint_mean [NeZero p] (hp : 2 ≤ p) (ho : 0 < (c.profile x).1)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hi : Integrable (cbSigned_joint c x hx H h z U U')
      ((checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x))) :
    let m := decide (x ∈ H)
    let r := if hm : x ∈ H then h ⟨x, hm⟩ else 0
    let f := if m then cbSigned_graph_score c x hx H h z U U' (checkerboardSliceSample c x hx r)
      else cbSigned_graph_score c x hx H h z U U' (checkerboardFullSample c x hx)
    let μ := (checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x)
    (∫ q, cbSigned_joint c x hx H h z U U' q ∂μ) =
      bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h *
        cbSignedHaar (cbSignedBath p m (c.profile x).2) (c.profile x).1 * ∫ q, f q ∂μ := by
  unfold cbSigned_joint at hi
  dsimp only
  by_cases hm : x ∈ H
  · have he : 6 ^ (c.profile x).2 = cbCurveBath true (c.profile x).2 := by
      simp [cbCurveBath, physicalRows]
    have hk := (cbCurve_row_size true ho (c.profile x).2).1
    rw [← he] at hk
    simp only [cbSigned_joint, dite_eq_left hm, decide_eq_true hm, ite_true] at hi ⊢
    exact cbSigned_draw_mean c x hx H h z U U' hp ho (lt_trans (by decide : 1 < 4) hk) hU hU' _
      (checkerboardSliceSample_measurePreserving c x hx (h ⟨x, hm⟩)).measurable
      (cbCurve_site_slice_rotation c x hx z (h ⟨x, hm⟩)) hi
  · have hk : 4 < p * 6 ^ (c.profile x).2 * 6 ^ (c.profile x).1 :=
      (cbCurve_row_size false ho (c.profile x).2).1.trans_le
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp))
    simp only [cbSigned_joint, dite_eq_right hm, decide_eq_false hm, Bool.false_eq_true, ite_false] at hi ⊢
    exact cbSigned_draw_mean c x hx H h z U U' hp ho (lt_trans (by decide : 1 < 4) hk) hU hU' _
      (checkerboardFullSample_measurePreserving c x hx).measurable
      (cbCurve_site_full_rotation c x hx) hi

theorem cbSigned_weight_cross {w e K x y b s : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    (h : e * |s| ≤ K * Real.sqrt (x * (b * y))) :
    |w * e * s| ≤ K * Real.sqrt ((w * x) * (b * (w * y))) := by
  rw [abs_mul, abs_of_nonneg (mul_nonneg hw he), mul_assoc,
    show w * x * (b * (w * y)) = w ^ 2 * (x * (b * y)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left h hw

theorem cbSigned_joint_bound [NeZero p] (hp : 2 ≤ p) (black : V → Bool) (hH : ∀ y ∈ H, black y = true)
    (ho : 0 < (c.profile x).1)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0))
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    (hi : Integrable (cbSigned_joint c x hx H h z U U')
      ((checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x))) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let μ := (checkerboardMixedSpectatorHaarLaw c x H 6 p).prod (gaussianGraphSiteLaw G 6 p x)
    |∫ q, cbSigned_joint c x hx H h z U U' q ∂μ| ≤
      373 / (100 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t *
        Real.sqrt ((bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h *
          cbSigned_projection c x hx H h z U U') * (cbWardSpectatorFactor c black x *
            checkerboardInputScore c x hx H U.val U'.val false h z)) := by
  intro m o t μ
  let r := if hm : x ∈ H then h ⟨x, hm⟩ else 0
  have hb := (cbSigned_fixed_exterior c x hx H h z U U' hp black hH m r ho
    (fun hp ↦ hne ⟨of_decide_eq_true hp.1, hp.2⟩) hU hU' hU₀).2
  rw [cbSigned_joint_mean c x hx H h z U U' hp ho hU hU' hi]
  have hk : 2 < cbSignedBath p m t * 6 ^ o :=
    (by decide : 2 < 4).trans ((cbCurve_row_size m ho t).1.trans_le
      (Nat.mul_le_mul_right _ (cbSigned_bath_le hp m t)))
  exact cbSigned_weight_cross (bornTiltWeight_nonneg _ _ _ _) (cbSigned_haar_nonneg hk) hb

end PEPSProofs.ReadoutBorn
