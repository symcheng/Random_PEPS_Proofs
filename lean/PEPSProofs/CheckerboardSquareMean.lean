import PEPSProofs.CheckerboardDeletionSquares

/-! Integrate the common square over all histories and tensors. The
discriminant bound works even if a square has zero mean. -/

open MeasureTheory
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

theorem checkerboard_cross_integrable {μ : Measure Ω} (s : Ω → CheckerboardSquares I)
    (hm : Integrable (fun z ↦ cbMatrix (s z)) μ) (hs : Integrable (fun z ↦ cbScalar (s z)) μ)
    (ht : Integrable (fun z ↦ cbTotal (s z)) μ) :
    Integrable (fun z ↦ cbCross (s z)) μ := by
  refine (((hm.add hs).sub ht).div_const 2).congr (ae_of_all _ fun z ↦ ?_)
  change (cbMatrix (s z) + cbScalar (s z) - cbTotal (s z)) / 2 = _
  rw [checkerboard_total_split]
  ring

theorem checkerboard_integral_pencil {μ : Measure Ω} (s : Ω → CheckerboardSquares I)
    (hm : Integrable (fun z ↦ cbMatrix (s z)) μ) (hs : Integrable (fun z ↦ cbScalar (s z)) μ)
    (ht : Integrable (fun z ↦ cbTotal (s z)) μ) (t : ℝ) :
    (∫ z, cbMatrix (s z) * (t * t) - 2 * cbCross (s z) * t + cbScalar (s z) ∂μ) =
      (∫ z, cbMatrix (s z) ∂μ) * (t * t) - 2 * (∫ z, cbCross (s z) ∂μ) * t +
        ∫ z, cbScalar (s z) ∂μ := by
  have hc := checkerboard_cross_integrable s hm hs ht
  have hm' := hm.mul_const (t * t)
  have hc' := (hc.const_mul 2).mul_const t
  have hdiff : Integrable (fun z ↦ cbMatrix (s z) * (t * t) - 2 * cbCross (s z) * t) μ := hm'.sub hc'
  rw [integral_add hdiff hs, integral_sub hm' hc', integral_mul_const,
    integral_mul_const, integral_const_mul]

/-- Average the entire one-parameter family of squares over the same
histories and the same original measure. -/
theorem checkerboard_mean_pencil {μ : Measure Ω} (s : J → Ω → CheckerboardSquares I)
    (hm : ∀ j, Integrable (fun z ↦ cbMatrix (s j z)) μ)
    (hs : ∀ j, Integrable (fun z ↦ cbScalar (s j z)) μ)
    (ht : ∀ j, Integrable (fun z ↦ cbTotal (s j z)) μ) (a t : ℝ) :
    let E := fun f : CheckerboardSquares I → ℝ ↦ (∑ j, ∫ z, f (s j z) ∂μ) / a
    E (fun q ↦ cbMatrix q * (t * t) - 2 * cbCross q * t + cbScalar q) =
      E cbMatrix * (t * t) - 2 * E cbCross * t + E cbScalar := by
  intro E
  dsimp only [E]
  simp_rw [fun j ↦ checkerboard_integral_pencil (s j) (hm j) (hs j) (ht j) t]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

theorem checkerboard_square_means {μ : Measure Ω} (s : J → Ω → CheckerboardSquares I)
    (hm : ∀ j, Integrable (fun z ↦ cbMatrix (s j z)) μ)
    (hs : ∀ j, Integrable (fun z ↦ cbScalar (s j z)) μ)
    (ht : ∀ j, Integrable (fun z ↦ cbTotal (s j z)) μ)
    (hw : ∀ j z, 0 ≤ (s j z).w) {a : ℝ} (ha : 0 ≤ a) :
    let E := fun f : CheckerboardSquares I → ℝ ↦ (∑ j, ∫ z, f (s j z) ∂μ) / a
    E cbTotal = E cbMatrix - 2 * E cbCross + E cbScalar ∧
    0 ≤ E cbMatrix ∧ 0 ≤ E cbScalar ∧ (E cbCross) ^ 2 ≤ E cbMatrix * E cbScalar := by
  intro E
  have h t := checkerboard_mean_pencil s hm hs ht a t
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : cbTotal = (fun q : CheckerboardSquares I ↦
        cbMatrix q * ((1 : ℝ) * 1) - 2 * cbCross q * 1 + cbScalar q) := by
      funext q
      simpa only [mul_one] using checkerboard_total_split q
    rw [he]
    simpa only [mul_one] using h 1
  · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦
      mul_nonneg (hw j z) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)) ha
  · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦
      mul_nonneg (hw j z) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)) ha
  · have hn (t : ℝ) : 0 ≤ E cbMatrix * (t * t) + (-(2 * E cbCross)) * t + E cbScalar := by
      rw [neg_mul, ← sub_eq_add_neg]
      exact le_trans (div_nonneg (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦
        checkerboard_pencil_nonneg (s j z) (hw j z) t) ha) (h t).le
    have hd := discrim_le_zero hn
    unfold discrim at hd
    linarith only [hd]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} [NeZero D] [NeZero p]

theorem checkerboard_site_squares (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (hm : ∀ h, Integrable (checkerboardLocalScore D c x hx H U B p cbMatrix h) (gaussianGraphLaw G D p))
    (hs : ∀ h, Integrable (checkerboardLocalScore D c x hx H U B p cbScalar h) (gaussianGraphLaw G D p)) :
    let E := checkerboardLocalMean D c x hx H U B p
    checkerboardCutMean D c H U B p = E cbMatrix - 2 * E cbCross + E cbScalar ∧
    0 ≤ E cbMatrix ∧ 0 ≤ E cbScalar ∧ (E cbCross) ^ 2 ≤ E cbMatrix * E cbScalar := by
  intro E
  rw [← checkerboard_local_mean_total hp c x hx H U B hu hb]
  exact checkerboard_square_means
    (fun (h : H → Fin p) (z : gaussianGraphSamples G D p) ↦
      checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h) hm hs
    (fun h ↦ (checkerboard_local_total hp c x hx H U B hu hb h).1)
    (fun h z ↦ checkerboard_squares_weight c x hx (gaussianGraphRows z) H U B h hu)
    (a := (p : ℝ) ^ H.card) (by positivity)

open CheckerboardStar (rootUpper rootUpper_nonneg le_rootUpper_sq matrixPrice scalarPrice
  crossPrice rows)

/-- The first cross price follows from the two squared estimates alone. -/
theorem checkerboard_cauchy_price {A B : ℚ} {M S C X Y : ℝ} (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hc : C ^ 2 ≤ M * S) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hm : M ≤ (A : ℝ) * X) (hs : S ≤ (B : ℝ) * Y) :
    -(2 * C) ≤ ((2 * rootUpper (A * B) : ℚ) : ℝ) * Real.sqrt (X * Y) := by
  let r := rootUpper (A * B)
  have hr : 0 ≤ (r : ℝ) := by exact_mod_cast rootUpper_nonneg (A * B)
  have hab : (A : ℝ) * (B : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast le_rootUpper_sq (A * B)
  have hsq : C ^ 2 ≤ ((r : ℝ) * Real.sqrt (X * Y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)]
    apply (hc.trans (mul_le_mul hm hs hS (hM.trans hm))).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right hab (mul_nonneg hx hy)
  have hle := le_of_sq_le_sq (a := -C) (by rwa [neg_sq]) (mul_nonneg hr (Real.sqrt_nonneg (X * Y)))
  rw [Rat.cast_mul, Rat.cast_ofNat, mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- In the exceptional three-input black row Cauchy--Schwarz is
already the cheaper of the two charges. -/
theorem checkerboard_black_three_cross :
    crossPrice true 1 0 =
      2 * rootUpper (matrixPrice true 1 0 * scalarPrice true 1 0) := by
  decide +kernel

def checkerboardSignedCoefficient (b : Bool) (o t : ℕ) :=
  373 / (50 * (rows b o t : ℚ)) * matrixPrice b o t

theorem checkerboard_cross_min (b : Bool) (o t : ℕ) {M S C X Y : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hc : C ^ 2 ≤ M * S) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hm : M ≤ (matrixPrice b o t : ℝ) * X) (hs : S ≤ (scalarPrice b o t : ℝ) * Y)
    (hsharp : ¬(b = true ∧ o = 1 ∧ t = 0) →
      -(2 * C) ≤ (checkerboardSignedCoefficient b o t : ℝ) * Real.sqrt (X * Y)) :
    -(2 * C) ≤ (crossPrice b o t : ℝ) * Real.sqrt (X * Y) := by
  have hfirst := checkerboard_cauchy_price hM hS hc hx hy hm hs
  by_cases he : b = true ∧ o = 1 ∧ t = 0
  · obtain ⟨rfl, rfl, rfl⟩ := he
    rwa [checkerboard_black_three_cross]
  have hA : 0 ≤ matrixPrice b o t := by
    unfold matrixPrice
    split
    · norm_num
    · exact div_nonneg (mul_nonneg (rootUpper_nonneg _) (by positivity)) (by positivity)
  have hle : checkerboardSignedCoefficient b o t ≤ 15 / (2 * (rows b o t : ℚ)) * matrixPrice b o t := by
    apply mul_le_mul_of_nonneg_right _ hA
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [crossPrice, Rat.cast_min, min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact le_min hfirst
    ((hsharp he).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.sqrt_nonneg _)))

end PEPSProofs.ReadoutBorn
