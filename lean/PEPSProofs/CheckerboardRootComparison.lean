import PEPSProofs.CheckerboardJointSampling
import PEPSProofs.StripLogRestoration

/-! Comparison at a measured root. Under the true full history, the
denominator of the projected cavity cancels. Only the fully traced
reference ratio needs an inverse moment. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn
open SequentialSampling (finiteTV normalizedMass sum_normalizedMass normalizedMass_pos)

variable {p : ℕ} [NeZero p]

theorem normalizedMass_TV_le_one (x y : Fin p → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    finiteTV (normalizedMass x) (normalizedMass y) ≤ 1 := by
  unfold finiteTV
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (g := fun i ↦ normalizedMass x i + normalizedMass y i) fun i _ ↦ ?_) ?_
  · exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (normalizedMass_pos x hx i),
      abs_of_pos (normalizedMass_pos y hy i)])
  rw [Finset.sum_add_distrib, sum_normalizedMass x hx, sum_normalizedMass y hy]
  norm_num

theorem scaled_TV_normalizedMass (x y : Fin p → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    (∑ i, x i) * finiteTV (normalizedMass x) (normalizedMass y) ≤ ∑ i, |x i - y i| := by
  let a := ∑ i, x i
  let b := ∑ i, y i
  have ha : 0 < a := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  have hb : 0 < b := Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty
  have hdiff : |b - a| ≤ ∑ i, |x i - y i| := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hs (i : Fin p) : a * |normalizedMass x i - normalizedMass y i| ≤
      |x i - y i| + |b - a| * normalizedMass y i := by
    have h₁ : a * normalizedMass x i = x i := mul_div_cancel₀ _ ha.ne'
    have h₂ : b * normalizedMass y i = y i := mul_div_cancel₀ _ hb.ne'
    rw [← abs_of_pos ha, ← abs_mul, mul_sub, h₁, abs_of_pos ha]
    have he : x i - a * normalizedMass y i =
        x i - y i + (b - a) * normalizedMass y i := by rw [sub_mul, h₂]; ring
    rw [he]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (normalizedMass_pos y hy i)])
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hs i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_normalizedMass y hy,
    mul_one] at hsum
  rw [finiteTV, ← mul_div_assoc, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  exact hsum.trans (add_le_add le_rfl hdiff)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {H M : Finset (TorusVertex L L)} {v : TorusVertex L L}

theorem sum_frozenInsertion (A : SquareTorusRows L D p) (h : H → Fin p) (hv : v ∈ M) :
    (∑ b, frozenInsertion A H h v M b) =
      (p : ℝ) * (partialContraction (bornDefectRows A H h) M /
        partialContraction (bornDefectRows A H h) (M.erase v)) := by
  let B := bornDefectRows A H h
  have he (b : Fin p) : checkerboardFrozenWeight A H h v (M.erase v) b =
      partialContraction B (M.erase v) := checkerboardFrozenWeight_erase A h v M b
  simp only [frozenInsertion, BiasConstant.insertion, Finset.insert_erase hv, he]
  rw [← Finset.sum_div, ← mul_div_assoc]
  congr 1
  let label := Equiv.funUnique (↥({v} : Finset TV)) (Fin p)
  rw [← Fintype.sum_equiv label (fun y ↦ partialContraction (bornDefectRows B {v} y) M)
    (checkerboardFrozenWeight A H h v M) ?_]
  · simpa only [Finset.card_singleton, pow_one] using sum_bornDefectContraction B (NeZero.ne p) {v} M
  intro y
  unfold checkerboardFrozenWeight
  change partialContraction (bornDefectRows B {v} y) M =
    partialContraction (bornDefectRows B {v} (fun _ ↦ label y)) M
  congr 2
  funext i
  exact congrArg y (Subsingleton.elim _ _)

def checkerboardRootDifference (A : SquareTorusRows L D p) (H : Finset TV) (h : H → Fin p)
    (v : TV) (M : Finset TV) : ℝ :=
  bornHistoryMass A H (Finset.univ.erase v) h *
    ((∑ b, |frozenInsertion A H h v Finset.univ b - frozenInsertion A H h v M b|) / p)

omit [NeZero p] in
theorem checkerboardRootDifference_nonneg (A : SquareTorusRows L D p) (h : H → Fin p)
    (v : TV) (M : Finset TV) : 0 ≤ checkerboardRootDifference A H h v M :=
  mul_nonneg (bornHistoryMass_nonneg _ _ _ _)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))

theorem checkerboard_root_cancel (A : SquareTorusRows L D p) (h : H → Fin p) (v : TV)
    (hRaw : 0 < partialContraction A (Finset.univ.erase v))
    (hOut : 0 < partialContraction (bornDefectRows A H h) (Finset.univ.erase v)) :
    bornHistoryMass A H Finset.univ h =
      (partialContraction A (Finset.univ.erase v) / partialContraction A Finset.univ) *
        bornHistoryMass A H (Finset.univ.erase v) h *
        ((∑ b, frozenInsertion A H h v Finset.univ b) / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [sum_frozenInsertion A h (Finset.mem_univ v)]
  unfold bornHistoryMass bornTiltWeight
  rw [mul_div_cancel_left₀ _ hp]
  field_simp [hRaw.ne', hOut.ne']

theorem checkerboard_root_error_le (A : SquareTorusRows L D p) (h : H → Fin p)
    (hv : v ∈ M) (hRaw : 0 < partialContraction A (Finset.univ.erase v))
    (hOut : 0 < partialContraction (bornDefectRows A H h) (Finset.univ.erase v))
    (hpos : ∀ b U, 0 < checkerboardFrozenWeight A H h v U b) :
    checkerboardFrozenHistoryError A H h v M ≤
      (partialContraction A (Finset.univ.erase v) / partialContraction A Finset.univ) *
        checkerboardRootDifference A H h v M := by
  have hi (U : Finset TV) (b : Fin p) : 0 < frozenInsertion A H h v U b :=
    div_pos (hpos b _) (hpos b _)
  rw [checkerboardFrozenHistoryError, ← normalizedMass_frozenInsertion A h hpos (Finset.mem_univ v),
    ← normalizedMass_frozenInsertion A h hpos hv, checkerboard_root_cancel A h v hRaw hOut,
    checkerboardRootDifference, mul_assoc, div_mul_eq_mul_div _ (p : ℝ), ← mul_assoc _ (bornHistoryMass _ _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (scaled_TV_normalizedMass _ _ (hi Finset.univ) (hi M))
      (Nat.cast_nonneg _))
    (mul_nonneg (div_nonneg hRaw.le (partialContraction_nonneg A _)) (bornHistoryMass_nonneg _ _ _ _))

theorem checkerboard_root_split (A : SquareTorusRows L D p) (hv : v ∈ M)
    (hRaw : ∀ U, 0 < partialContraction A U)
    (hOut : ∀ h : H → Fin p, 0 < partialContraction (bornDefectRows A H h) (Finset.univ.erase v))
    (hpos : ∀ (h : H → Fin p) b U, 0 < checkerboardFrozenWeight A H h v U b)
    {t : ℝ} (ht : 0 < t) :
    (∑ h : H → Fin p, checkerboardFrozenHistoryError A H h v M) ≤
      t * (partialContraction A (Finset.univ.erase v) / partialContraction A Finset.univ) +
        (∑ h : H → Fin p, checkerboardRootDifference A H h v M) / t := by
  let R := partialContraction A (Finset.univ.erase v) / partialContraction A Finset.univ
  have hR : 0 ≤ R := (div_pos (hRaw _) (hRaw _)).le
  have hn : 0 ≤ ∑ h : H → Fin p, checkerboardRootDifference A H h v M :=
    Finset.sum_nonneg fun h _ ↦ checkerboardRootDifference_nonneg A h v M
  rcases le_total 1 (t * R) with he | he
  · refine le_trans ?_ (le_add_of_le_of_nonneg he (div_nonneg hn ht.le))
    rw [← sum_bornHistoryMass A (NeZero.ne p) H Finset.univ (hRaw _).ne']
    refine Finset.sum_le_sum fun h _ ↦ ?_
    exact mul_le_of_le_one_right (bornHistoryMass_nonneg _ _ _ _)
      (normalizedMass_TV_le_one _ _ (fun b ↦ hpos h b Finset.univ) (fun b ↦ hpos h b M))
  refine le_add_of_nonneg_of_le (mul_nonneg ht.le hR) ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  refine (checkerboard_root_error_le A h hv (hRaw _) (hOut h) (hpos h)).trans ?_
  rw [le_div_iff₀ ht, mul_right_comm, mul_comm _ t]
  exact mul_le_of_le_one_left (checkerboardRootDifference_nonneg _ _ _ _) he

theorem checkerboard_reference_inverse (hD : D ≠ 0) (hp : 1 < p) (v : TV) :
    let μ := gaussianGraphLaw (TG) D p
    let R := gaussianRestorationRatio (G := TG) (D := D) (p := p)
      Finset.univ (Finset.univ.erase v)
    Integrable R μ ∧ (∫ z, R z ∂μ) ≤ (p : ℝ) / (p - 1) := by
  intro μ R
  have hr := (gaussianRestoration_moments (G := TG) hD hp (Finset.univ.erase v) {v}
    (by simp)).2
  have he : Finset.univ.erase v ∪ {v} = (Finset.univ : Finset TV) := by
    ext w
    by_cases h : w = v <;> simp [h]
  rw [he, Finset.card_singleton, pow_one] at hr
  have hn : 0 ≤ᵐ[μ] R :=
    ae_of_all _ fun _ ↦ div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _)
  have hi : Integrable R μ := ⟨(measurable_gaussianRestorationRatio _ _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hr.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hr
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hr

theorem checkerboard_integrated_split (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset TV) (hv : v ∈ M) (hfresh : v ∉ H)
    (Y : gaussianGraphSamples (TG) D p → ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := gaussianGraphLaw (TG) D p
    let Δ := fun z : gaussianGraphSamples (TG) D p ↦
      ∑ h : H → Fin p, checkerboardRootDifference (gaussianGraphRows z) H h v M
    Integrable Y μ → (∀ᵐ z ∂μ, Δ z / t ≤ Y z) →
    (∫ z, ∑ h : H → Fin p, checkerboardFrozenHistoryError (gaussianGraphRows z) H h v M ∂μ) ≤
      t * ((p : ℝ) / (p - 1)) + (∫ z, Y z ∂μ) := by
  intro μ Δ hY hΔ
  let R := gaussianRestorationRatio (G := TG) (D := D) (p := p)
    Finset.univ (Finset.univ.erase v)
  obtain ⟨hi, hb⟩ := checkerboard_reference_inverse hD hp v
  have hr : ∀ᵐ z ∂μ, ∀ h : H → Fin p, 0 <
      partialContraction (bornDefectRows (gaussianGraphRows z) H h) (Finset.univ.erase v) := by
    exact ae_all_iff.mpr fun h ↦ (gaussianGraph_bornDefect_ae_pos (G := TG) hD
      (NeZero.ne p) H h).mono fun _ hz ↦ hz _
  have hw : ∀ᵐ z ∂μ, ∀ (h : H → Fin p) b U,
      0 < checkerboardFrozenWeight (gaussianGraphRows z) H h v U b :=
    ae_all_iff.mpr fun h ↦ checkerboardFrozenWeight_ae_pos hD h hfresh
  refine le_trans (b := ∫ z, t * R z + Y z ∂μ) ?_ ?_
  · apply integral_mono_ae
      (integrable_finsetSum _ (fun h _ ↦ checkerboardFrozenHistoryError_integrable
        hD H h v hfresh M)) ((hi.const_mul t).add hY)
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := TG) hD hp, hr, hw, hΔ]
      with z hA hOut hpos hle
    exact (checkerboard_root_split _ hv hA hOut hpos ht).trans (add_le_add le_rfl hle)
  rw [integral_add (hi.const_mul t) hY, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb ht.le) le_rfl

end PEPSProofs.ReadoutBorn
