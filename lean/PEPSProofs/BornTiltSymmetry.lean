import PEPSProofs.GraphGaussian
import PEPSProofs.ReadoutClosedRows

/-! Outcome symmetry for sharp Born histories on a partially active Gaussian
graph. The selected physical row has the rank-one Gram without the factor
`1 / p` that is present in the unmeasured Gram. -/

open MeasureTheory QICLean.ComplexGaussian ManyBody
open scoped BigOperators ComplexConjugate ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- At reported sites every row is set to the selected physical row. -/
def bornDefectRows (A : SiteRows G D p) (H : Finset V) (y : H → Fin p) : SiteRows G D p :=
  fun v s ↦ if hv : v ∈ H then A v (y ⟨v, hv⟩) else A v s

/-- The ratio of the defect network to the network with no reported outcomes. -/
def bornTiltWeight (A : SiteRows G D p) (H U : Finset V) (y : H → Fin p) : ℝ :=
  partialContraction (bornDefectRows A H y) U / partialContraction A U

/-- Sharp marginal with all the sites outside the retained set inactive.
Labels at inactive history sites, if included, are dummy uniform labels. -/
def bornHistoryMass (A : SiteRows G D p) (H U : Finset V) (y : H → Fin p) : ℝ :=
  bornTiltWeight A H U y / (p : ℝ) ^ H.card

omit [Fintype V] in
theorem bornDefectRows_gram (hp : p ≠ 0) (A : SiteRows G D p) (H : Finset V)
    (y : H → Fin p) (v : H) (i j : SiteIndex G D v) :
    activeGram (bornDefectRows A H y) v i j = A v (y v) i * conj (A v (y v) j) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  simp only [activeGram, Matrix.of_apply, bornDefectRows, dite_eq_left v.property,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hp', one_mul]

private def defectOperator (A : SiteRows G D p) (U : Finset V) (v : V)
    (a : Fin p) : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  if v ∈ U then Matrix.of fun i j ↦ A v a i * conj (A v a j) else 1

private theorem sum_defectOperator (A : SiteRows G D p) (hp : p ≠ 0) (U : Finset V)
    (v : V) (i j : SiteIndex G D v) :
    (∑ a : Fin p, defectOperator A U v a i j) = (p : ℂ) * activityOperators A U v i j := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  by_cases hv : v ∈ U
  · simp only [defectOperator, activityOperators, hv, ite_true, Matrix.of_apply, activeGram,
      ← mul_assoc, mul_inv_cancel₀ hp', one_mul]
  · simp [defectOperator, activityOperators, hv, nsmul_eq_mul]

private theorem product_sum_bornDefect (A : SiteRows G D p) (hp : p ≠ 0) (H U : Finset V)
    (i j : ∀ v, SiteIndex G D v) :
    (∑ y : H → Fin p, ∏ v, activityOperators (bornDefectRows A H y) U v (i v) (j v)) =
      (p : ℂ) ^ H.card * ∏ v, activityOperators A U v (i v) (j v) := by
  let f (v : V) := activityOperators A U v (i v) (j v)
  have hProd (y : H → Fin p) :
      (∏ v, activityOperators (bornDefectRows A H y) U v (i v) (j v)) =
        (∏ v : H, defectOperator A U v.val (y v) (i v) (j v)) * ∏ v : ↑(Hᶜ), f v := by
    rw [← Finset.prod_mul_prod_compl H, ← Finset.prod_coe_sort H, ← Finset.prod_coe_sort Hᶜ]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v.val ∈ U
      · simpa only [activityOperators, defectOperator, hv, ite_true, Matrix.of_apply] using
          bornDefectRows_gram hp A H y v (i v) (j v)
      · simp [activityOperators, defectOperator, hv]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [f, activityOperators, activeGram, bornDefectRows, Finset.mem_compl.mp v.property]
  simp_rw [hProd, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v : H ↦ fun a : Fin p ↦ defectOperator A U v.val a (i v) (j v))]
  simp_rw [sum_defectOperator A hp, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, mul_assoc]
  change (p : ℂ) ^ H.card * ((∏ v : H, f v) * ∏ v : ↑(Hᶜ), f v) = _
  rw [Finset.prod_coe_sort H f, Finset.prod_coe_sort Hᶜ f, Finset.prod_mul_prod_compl H]

/-- Summing all sharp histories gives the unreported contraction times their
number, for every retained set, including a proper exterior. -/
theorem sum_bornDefectContraction (A : SiteRows G D p) (hp : p ≠ 0) (H U : Finset V) :
    (∑ y : H → Fin p, partialContraction (bornDefectRows A H y) U) =
      (p : ℝ) ^ H.card * partialContraction A U := by
  unfold partialContraction
  rw [← Finset.sum_div, ← mul_div_assoc]
  simp only [doubleContraction]
  rw [← Complex.re_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (H → Fin p))), product_sum_bornDefect A hp H U,
    ← Finset.mul_sum]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem bornTiltWeight_nonneg (A : SiteRows G D p) (H U : Finset V) (y : H → Fin p) :
    0 ≤ bornTiltWeight A H U y :=
  div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _)

theorem bornHistoryMass_nonneg (A : SiteRows G D p) (H U : Finset V) (y : H → Fin p) :
    0 ≤ bornHistoryMass A H U y :=
  div_nonneg (bornTiltWeight_nonneg A H U y) (by positivity)

theorem sum_bornHistoryMass (A : SiteRows G D p) (hp : p ≠ 0) (H U : Finset V)
    (hU : partialContraction A U ≠ 0) : (∑ y, bornHistoryMass A H U y) = 1 := by
  simp only [bornHistoryMass, bornTiltWeight]
  rw [← Finset.sum_div, ← Finset.sum_div, sum_bornDefectContraction A hp H U,
    mul_div_cancel_right₀ _ hU, div_self]
  exact pow_ne_zero _ (by exact_mod_cast hp)

/-- The full-retention sharp history is the usual conditional-outcome Born
weight of the TNLean state, divided by its squared norm. -/
theorem bornHistoryMass_univ_eq_bornWeight (A : SiteRows G D p) (hp : p ≠ 0)
    (hD : D ≠ 0) (H : Finset V) (y : H → Fin p) :
    bornHistoryMass A H Finset.univ y = bornWeight (siteRowsTensor A) H y / graphSquaredNorm A := by
  let s := (p : ℝ) ^ (Fintype.card V - H.card) * (D : ℝ) ^ Fintype.card (Edge G)
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hDE : (D : ℝ) ^ Fintype.card (Edge G) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD)
  have hs : s ≠ 0 := mul_ne_zero (pow_ne_zero _ hP) hDE
  have hBody :
      (∑ ket : TNLean.PEPS.VirtualConfig (siteRowsTensor A),
        ∑ bra : TNLean.PEPS.VirtualConfig (siteRowsTensor A), ∏ v : V,
          outcomeEntry (siteRowsTensor A) H y v ket bra / (if v ∈ H then 1 else (p : ℂ))) =
      doubleContraction (activityOperators (bornDefectRows A H y) Finset.univ) := by
    unfold doubleContraction
    refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ H
    · simpa [outcomeEntry, outcomeRows, hv, siteRowsTensor, activityOperators, Complex.star_def] using
        (bornDefectRows_gram hp A H y ⟨v, hv⟩ (atSite v ket) (atSite v bra)).symm
    · simp [outcomeEntry, outcomeRows, hv, siteRowsTensor, activityOperators, activeGram,
        bornDefectRows, div_eq_mul_inv, mul_comm]
  have hNum : bornWeight (siteRowsTensor A) H y =
      s * partialContraction (bornDefectRows A H y) Finset.univ := by
    have h := bornWeight_eq_normalizedDoubleLayer (siteRowsTensor A) hp H y
    rw [hBody] at h
    have hRe := congrArg Complex.re h
    simp only [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hRe
    rw [hRe]
    unfold s partialContraction
    field_simp
  have hDen : graphSquaredNorm A =
      s * ((p : ℝ) ^ H.card * partialContraction A Finset.univ) := by
    rw [graphSquaredNorm_eq_partialContraction A hp hD]
    have hExp : (p : ℝ) ^ Fintype.card V = (p : ℝ) ^ (Fintype.card V - H.card) * (p : ℝ) ^ H.card := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ H)]
    rw [hExp]
    unfold s
    ring
  rw [hNum, hDen, mul_div_mul_left _ _ hs]
  simp only [bornHistoryMass, bornTiltWeight, div_div, mul_comm (partialContraction A _)]

/-- Reindexing the physical label of each site preserves the true Gaussian law. -/
def bornPermuteSample (e : V → Equiv.Perm (Fin p)) :
    gaussianGraphSamples G D p ≃ᵐ gaussianGraphSamples G D p :=
  MeasurableEquiv.piCongrRight fun v ↦
    (reindexSample ((e v).prodCongr (Equiv.refl (Fin (Fintype.card (SiteIndex G D v)))))).toHomeomorph.toMeasurableEquiv

theorem bornPermuteSample_measurePreserving (e : V → Equiv.Perm (Fin p)) :
    MeasurePreserving (bornPermuteSample (G := G) (D := D) e)
      (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) :=
  measurePreserving_pi _ _ fun v ↦ reindexSample_measurePreserving
    ((e v).prodCongr (Equiv.refl (Fin (Fintype.card (SiteIndex G D v)))))

/-- The same row permutation expressed in graph tensor indices. -/
def bornPermuteRows (e : V → Equiv.Perm (Fin p)) (A : SiteRows G D p) : SiteRows G D p :=
  fun v s ↦ A v ((e v).symm s)

theorem gaussianGraphRows_bornPermuteSample (e : V → Equiv.Perm (Fin p))
    (z : gaussianGraphSamples G D p) :
    gaussianGraphRows (bornPermuteSample e z) = bornPermuteRows e (gaussianGraphRows z) := by
  funext v s i
  change coordinate (s, Fintype.equivFin _ i) (reindexSample ((e v).prodCongr (Equiv.refl _)) (z v)) = _
  rw [coordinate_reindexSample]
  rfl

theorem partialContraction_bornPermuteRows (e : V → Equiv.Perm (Fin p))
    (A : SiteRows G D p) (U : Finset V) :
    partialContraction (bornPermuteRows e A) U = partialContraction A U := by
  have hGram (v : V) : activeGram (bornPermuteRows e A) v = activeGram A v := by
    ext i j
    simp only [activeGram, Matrix.of_apply, bornPermuteRows]
    congr 1
    exact Fintype.sum_equiv (e v).symm _ _ fun _ ↦ rfl
  have hOps : activityOperators (bornPermuteRows e A) U = activityOperators A U := by
    funext v
    by_cases hv : v ∈ U
    · simp only [activityOperators, hv, ite_true, hGram]
    · simp only [activityOperators, hv, ite_false]
  simp only [partialContraction, hOps]

theorem bornHistoryMass_bornPermuteRows (e : V → Equiv.Perm (Fin p))
    (A : SiteRows G D p) (H U : Finset V) (y : H → Fin p) :
    bornHistoryMass (bornPermuteRows e A) H U y =
      bornHistoryMass A H U (fun v ↦ (e v.val).symm (y v)) := by
  have hRows : bornDefectRows (bornPermuteRows e A) H y =
      bornPermuteRows e (bornDefectRows A H (fun v ↦ (e v.val).symm (y v))) := by
    funext v s i
    by_cases hv : v ∈ H <;> simp [bornDefectRows, bornPermuteRows, hv]
  simp only [bornHistoryMass, bornTiltWeight, hRows, partialContraction_bornPermuteRows]

/-- Swap an arbitrary reference history with another history, at those sites
only. -/
def bornHistorySwap {H : Finset V} (ref y : H → Fin p) (v : V) : Equiv.Perm (Fin p) :=
  if hv : v ∈ H then Equiv.swap (ref ⟨v, hv⟩) (y ⟨v, hv⟩) else Equiv.refl _

theorem bornHistoryMass_bornHistorySwap {H : Finset V} (ref y : H → Fin p)
    (A : SiteRows G D p) (U : Finset V) :
    bornHistoryMass (bornPermuteRows (bornHistorySwap ref y) A) H U ref =
      bornHistoryMass A H U y := by
  rw [bornHistoryMass_bornPermuteRows]
  congr 1
  funext v
  simp [bornHistorySwap, v.property]

/-- A fixed history contraction is measurable in the underlying Gaussian tensors. -/
theorem measurable_gaussianGraph_bornDefectContraction (H U : Finset V) (y : H → Fin p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      partialContraction (bornDefectRows (gaussianGraphRows z) H y) U) := by
  have hEntry (v : V) (s : Fin p) (i : SiteIndex G D v) :
      Measurable (fun z : gaussianGraphSamples G D p ↦ bornDefectRows (gaussianGraphRows z) H y v s i) := by
    by_cases hv : v ∈ H
    · simp only [bornDefectRows, dite_eq_left hv]
      fun_prop
    · simp only [bornDefectRows, dite_eq_right hv]
      fun_prop
  have hOp (v : V) (i j : SiteIndex G D v) :
      Measurable (fun z : gaussianGraphSamples G D p ↦
        activityOperators (bornDefectRows (gaussianGraphRows z) H y) U v i j) := by
    by_cases hv : v ∈ U
    · simp only [activityOperators, hv, ite_true, activeGram, Matrix.of_apply]
      fun_prop
    · simp only [activityOperators, hv, ite_false]
      exact measurable_const
  simp only [partialContraction, doubleContraction, Complex.re_sum]
  exact (Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_prod _ fun v _ ↦
      hOp v (atSite v a) (atSite v b))).div_const _

@[fun_prop]
theorem measurable_gaussianGraph_bornTiltWeight (H U : Finset V) (y : H → Fin p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ bornTiltWeight (gaussianGraphRows z) H U y) := by
  unfold bornTiltWeight
  have hf := measurable_gaussianGraph_bornDefectContraction (G := G) (D := D) H U y
  have hg := measurable_gaussianGraph_partialContraction (G := G) (D := D) (p := p) U
  exact measurable_div.comp (hf.prodMk hg)

@[fun_prop]
theorem measurable_gaussianGraph_bornHistoryMass (H U : Finset V) (y : H → Fin p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ bornHistoryMass (gaussianGraphRows z) H U y) := by
  exact (measurable_gaussianGraph_bornTiltWeight (G := G) (D := D) H U y).div_const _

private theorem bornTiltWeight_eq_card_mul_mass (A : SiteRows G D p) (hp : p ≠ 0)
    (H U : Finset V) (ref : H → Fin p) :
    bornTiltWeight A H U ref = (Fintype.card (H → Fin p) : ℝ) * bornHistoryMass A H U ref := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, bornHistoryMass]
  have h : (p : ℝ) ^ H.card ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

/-- A nonnegative history-equivariant observable has the same mean under
Born sampling as at one fixed history under its tilted Gaussian law.
The integral permits unbounded observables with infinite expectation. -/
theorem gaussianGraph_bornTilt_lintegral (hp : p ≠ 0) (H U : Finset V) (ref : H → Fin p)
    (g : gaussianGraphSamples G D p → (H → Fin p) → ℝ≥0∞)
    (hg : ∀ y, AEMeasurable (fun z ↦ g z y) (gaussianGraphLaw G D p))
    (hEquiv : ∀ y, ∀ᵐ z ∂gaussianGraphLaw G D p,
      g (bornPermuteSample (bornHistorySwap ref y) z) ref = g z y) :
    (∫⁻ z, ∑ y, ENNReal.ofReal (bornHistoryMass (gaussianGraphRows z) H U y) * g z y
      ∂gaussianGraphLaw G D p) =
      ∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H U ref) * g z ref
        ∂gaussianGraphLaw G D p := by
  let μ := gaussianGraphLaw G D p
  let W (y : H → Fin p) (z : gaussianGraphSamples G D p) :=
    ENNReal.ofReal (bornHistoryMass (gaussianGraphRows z) H U y)
  have hW (y : H → Fin p) : Measurable (W y) :=
    (measurable_gaussianGraph_bornHistoryMass H U y).ennreal_ofReal
  have hEq (y : H → Fin p) :
      (∫⁻ z, W y z * g z y ∂μ) = ∫⁻ z, W ref z * g z ref ∂μ := by
    let e := bornHistorySwap ref y
    let R := bornPermuteSample (G := G) (D := D) e
    calc
      _ = ∫⁻ z, W ref (R z) * g (R z) ref ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hEquiv y] with z hz
        rw [hz]
        unfold W
        rw [gaussianGraphRows_bornPermuteSample, bornHistoryMass_bornHistorySwap]
      _ = _ := (bornPermuteSample_measurePreserving e).lintegral_comp_emb
        R.measurableEmbedding (fun z ↦ W ref z * g z ref)
  have hScale (z : gaussianGraphSamples G D p) :
      (Fintype.card (H → Fin p) : ℝ≥0∞) * W ref z =
        ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H U ref) := by
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card (H → Fin p)))]
    exact congrArg ENNReal.ofReal (bornTiltWeight_eq_card_mul_mass (gaussianGraphRows z) hp H U ref).symm
  change (∫⁻ z, ∑ y, W y z * g z y ∂μ) = _
  have hMeas (y : H → Fin p) : AEMeasurable (fun z ↦ W y z * g z y) μ :=
    (hW y).aemeasurable.mul (hg y)
  rw [lintegral_finsetSum' _ (fun y _ ↦ hMeas y)]
  simp_rw [hEq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← lintegral_const_mul'' _ (hMeas ref)]
  simp_rw [← mul_assoc, hScale, μ]

/-- The same history reduction for an ordinary integrable observable. -/
theorem gaussianGraph_bornTilt_integral (hp : p ≠ 0) (H U : Finset V) (ref : H → Fin p)
    (g : gaussianGraphSamples G D p → (H → Fin p) → ℝ)
    (hg : ∀ y, AEMeasurable (fun z ↦ g z y) (gaussianGraphLaw G D p))
    (hg₀ : ∀ y, ∀ᵐ z ∂gaussianGraphLaw G D p, 0 ≤ g z y)
    (hEquiv : ∀ y, ∀ᵐ z ∂gaussianGraphLaw G D p,
      g (bornPermuteSample (bornHistorySwap ref y) z) ref = g z y)
    (hInt : Integrable (fun z ↦ bornTiltWeight (gaussianGraphRows z) H U ref * g z ref)
      (gaussianGraphLaw G D p)) :
    Integrable (fun z ↦ ∑ y, bornHistoryMass (gaussianGraphRows z) H U y * g z y)
      (gaussianGraphLaw G D p) ∧
      (∫ z, ∑ y, bornHistoryMass (gaussianGraphRows z) H U y * g z y ∂gaussianGraphLaw G D p) =
        ∫ z, bornTiltWeight (gaussianGraphRows z) H U ref * g z ref ∂gaussianGraphLaw G D p := by
  let μ := gaussianGraphLaw G D p
  let f (z : gaussianGraphSamples G D p) := ∑ y, bornHistoryMass (gaussianGraphRows z) H U y * g z y
  let ℓ (z : gaussianGraphSamples G D p) := bornTiltWeight (gaussianGraphRows z) H U ref * g z ref
  have hAll : ∀ᵐ z ∂μ, ∀ y, 0 ≤ g z y := ae_all_iff.mpr hg₀
  have hf₀ : 0 ≤ᵐ[μ] f := by
    filter_upwards [hAll] with z hz
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (bornHistoryMass_nonneg _ _ _ _) (hz y)
  have hℓ₀ : 0 ≤ᵐ[μ] ℓ := by
    filter_upwards [hg₀ ref] with z hz
    exact mul_nonneg (bornTiltWeight_nonneg _ _ _ _) hz
  have hf : AEMeasurable f μ := by
    refine Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_
    exact (measurable_gaussianGraph_bornHistoryMass H U y).aemeasurable.mul (hg y)
  have hEq : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) = ∫⁻ z, ENNReal.ofReal (ℓ z) ∂μ := by
    calc
      _ = ∫⁻ z, ∑ y, ENNReal.ofReal (bornHistoryMass (gaussianGraphRows z) H U y) *
          ENNReal.ofReal (g z y) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hAll] with z hz
        unfold f
        rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (bornHistoryMass_nonneg _ _ _ _) (hz y)]
        exact Finset.sum_congr rfl fun y _ ↦ ENNReal.ofReal_mul (bornHistoryMass_nonneg _ _ _ _)
      _ = ∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H U ref) * ENNReal.ofReal (g z ref) ∂μ :=
        gaussianGraph_bornTilt_lintegral hp H U ref (fun z y ↦ ENNReal.ofReal (g z y))
          (fun y ↦ (hg y).ennreal_ofReal) (fun y ↦ (hEquiv y).mono (fun _ hz ↦ congrArg ENNReal.ofReal hz))
      _ = _ := lintegral_congr fun z ↦ (ENNReal.ofReal_mul (bornTiltWeight_nonneg _ _ _ _)).symm
  change Integrable f μ ∧ (∫ z, f z ∂μ) = ∫ z, ℓ z ∂μ
  constructor
  · rw [← lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hf₀, hEq]
    exact (lintegral_ofReal_ne_top_iff_integrable hInt.aestronglyMeasurable hℓ₀).mpr hInt
  · rw [integral_eq_lintegral_of_nonneg_ae hf₀ hf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hℓ₀ hInt.aestronglyMeasurable, hEq]

/-- For almost every Gaussian tensor realization and every retained set,
sharp histories form a probability distribution. -/
theorem gaussianGraph_bornHistoryMass_ae_sum (hD : D ≠ 0) (hp : 1 < p) (H : Finset V) :
    ∀ᵐ z ∂gaussianGraphLaw G D p, ∀ U, ∑ y, bornHistoryMass (gaussianGraphRows z) H U y = 1 := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with z hz U
  exact sum_bornHistoryMass _ (zero_lt_one.trans hp).ne' H U (hz U).ne'

/-- The single-history tilt has total mass one, also after retaining only
an exterior of the graph. -/
theorem gaussianGraph_bornTiltWeight_lintegral (hD : D ≠ 0) (hp : 1 < p)
    (H U : Finset V) (ref : H → Fin p) :
    (∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H U ref)
      ∂gaussianGraphLaw G D p) = 1 := by
  have h := gaussianGraph_bornTilt_lintegral (G := G) (D := D) (zero_lt_one.trans hp).ne' H U ref
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const.aemeasurable) (fun _ ↦ ae_of_all _ (fun _ ↦ rfl))
  simp only [mul_one] at h
  rw [← h]
  have hSum : (fun z : gaussianGraphSamples G D p ↦
      ∑ y, ENNReal.ofReal (bornHistoryMass (gaussianGraphRows z) H U y)) =ᵐ[gaussianGraphLaw G D p] fun _ ↦ 1 := by
    filter_upwards [gaussianGraph_bornHistoryMass_ae_sum (G := G) hD hp H] with z hz
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ bornHistoryMass_nonneg (gaussianGraphRows z) H U y),
      hz U, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hSum, lintegral_one, measure_univ]

/-- Ordinary expectation and integrability of the probability tilt. -/
theorem gaussianGraph_bornTiltWeight_integral (hD : D ≠ 0) (hp : 1 < p)
    (H U : Finset V) (ref : H → Fin p) :
    let w := fun z : gaussianGraphSamples G D p ↦ bornTiltWeight (gaussianGraphRows z) H U ref
    Integrable w (gaussianGraphLaw G D p) ∧ (∫ z, w z ∂gaussianGraphLaw G D p) = 1 := by
  intro w
  have hMeas : Measurable w := measurable_gaussianGraph_bornTiltWeight H U ref
  have hNN : 0 ≤ᵐ[gaussianGraphLaw G D p] w := ae_of_all _ fun z ↦
    bornTiltWeight_nonneg (gaussianGraphRows z) H U ref
  have hOne := gaussianGraph_bornTiltWeight_lintegral (G := G) hD hp H U ref
  have hInt : Integrable w (gaussianGraphLaw G D p) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable hNN]
    change (∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H U ref)
      ∂gaussianGraphLaw G D p) ≠ _
    rw [hOne]
    exact ENNReal.one_ne_top
  exact ⟨hInt, (integral_eq_lintegral_of_nonneg_ae hNN hMeas.aestronglyMeasurable).trans
    (congrArg ENNReal.toReal hOne)⟩

end PEPSProofs.ReadoutBorn
