import PEPSProofs.BornTiltEstimate
import PEPSProofs.BornTiltRegionBound
import PEPSProofs.BornTiltSupportSecondMoment
import PEPSProofs.BornTiltWeightedHolder
import PEPSProofs.ReadoutDeletionNeighborhoodOrder

/-! Algebraic assembly of a single connecting-support term under a Born
tilt. The two inverse factors correspond to the two possible holes. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The two-hole activity reads only tensors in its support. -/
theorem crossRatioTwoHoleActivity_congr_on {A A' : SiteRows G D p}
    (U S : Finset V) (v w : V) (hv : v ∈ S) (hw : w ∈ S) (h : ∀ u ∈ S, A u = A' u) :
    crossRatioTwoHoleActivity A U S v w = crossRatioTwoHoleActivity A' U S v w := by
  have hg (u : V) (hu : u ∈ S) : activeGram A u = activeGram A' u := by simp [activeGram, h u hu]
  have hm (u : V) (hu : u ∈ S) : activityOperators A (insert w U) u = activityOperators A' (insert w U) u := by
    by_cases hU : u ∈ insert w U <;> simp [activityOperators, hU, hg u hu]
  have hrep : replicaActivity (activityOperators A (insert w U)) (Finset.univ.erase w) (S.erase v) v (activeGram A v) =
      replicaActivity (activityOperators A' (insert w U)) (Finset.univ.erase w) (S.erase v) v (activeGram A' v) := by
    funext u
    by_cases huv : u = v
    · subst u
      simp only [replicaActivity, Function.update_self, hg v hv, hm v hv]
    · by_cases hu : u ∈ S.erase v
      · simp only [replicaActivity, Function.update_of_ne huv, hu, ite_true, hm u (Finset.mem_of_mem_erase hu)]
      · simp only [replicaActivity, Function.update_of_ne huv, hu, ite_false]
  simp only [crossRatioTwoHoleActivity, hrep, hg w hw]

private theorem bornDefectRows_eq_at (K : Finset V) (a : K → Fin p)
    (z z' : gaussianGraphSamples G D p) (u : V) (h : z u = z' u) :
    bornDefectRows (gaussianGraphRows z) K a u = bornDefectRows (gaussianGraphRows z') K a u := by
  have hrow : gaussianGraphRows z u = gaussianGraphRows z' u := by
    funext s i
    simp only [gaussianGraphRows, h]
  funext s
  simp only [bornDefectRows, hrow]

/-- Local dependence also holds after copying the selected physical rows
of a prescribed history. -/
theorem bornDefectTwoHoleActivity_congr_on (K : Finset V) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hv : v ∈ S) (hw : w ∈ S)
    (z z' : gaussianGraphSamples G D p) (h : ∀ u ∈ S, z u = z' u) :
    crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w =
      crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z') K a) U S v w :=
  crossRatioTwoHoleActivity_congr_on U S v w hv hw (fun u hu ↦ bornDefectRows_eq_at K a z z' u (h u hu))

/-- The activity in the exact two-hole expansion is measurable in the
original Gaussian tensor entries. -/
theorem measurable_bornDefectTwoHoleActivity (K : Finset V) (a : K → Fin p)
    (U S : Finset V) (v w : V) : Measurable (fun z : gaussianGraphSamples G D p ↦
      crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w) := by
  classical
  let A := fun z : gaussianGraphSamples G D p ↦ bornDefectRows (gaussianGraphRows z) K a
  let M := fun z ↦ activityOperators (A z) (insert w U)
  have hRow (u : V) (s : Fin p) (i : SiteIndex G D u) : Measurable fun z ↦ A z u s i := by
    by_cases hu : u ∈ K
    · simp only [A, bornDefectRows, dite_eq_left hu]
      fun_prop
    · simp only [A, bornDefectRows, dite_eq_right hu]
      fun_prop
  have hGram (u : V) (i j : SiteIndex G D u) : Measurable fun z ↦ activeGram (A z) u i j := by
    simp only [activeGram, Matrix.of_apply]
    fun_prop
  have hM (u : V) (i j : SiteIndex G D u) : Measurable fun z ↦ M z u i j := by
    by_cases hu : u ∈ insert w U
    · simpa only [M, activityOperators, hu, ite_true] using hGram u i j
    · simp only [M, activityOperators, hu, ite_false]
      exact measurable_const
  let R := fun z ↦ replicaActivity (M z) (Finset.univ.erase w) (S.erase v) v (activeGram (A z) v)
  have hR (u : V) (i j : ReplicaIndex G D u) : Measurable fun z ↦ R z u i j := by
    by_cases hu : u = v
    · subst u
      simp only [R, replicaActivity, Function.update_self, Matrix.sub_apply, replicaTensor, Matrix.of_apply]
      fun_prop
    · by_cases hS : u ∈ S.erase v
      · by_cases hB : u ∈ Finset.univ.erase w <;>
          simp only [R, replicaActivity, Function.update_of_ne hu, hS, ite_true, hB, ite_false,
            Matrix.sub_apply, replicaTensor, Matrix.of_apply] <;> fun_prop
      · simp only [R, replicaActivity, Function.update_of_ne hu, hS, ite_false]
        exact measurable_const
  let T := fun z ↦ Function.update (R z) w
    (replicaTensor (activeGram (A z) w) 1 - replicaTensor 1 (activeGram (A z) w))
  have hT (u : V) (i j : ReplicaIndex G D u) : Measurable fun z ↦ T z u i j := by
    by_cases hu : u = w
    · subst u
      simp only [T, Function.update_self, Matrix.sub_apply, replicaTensor, Matrix.of_apply]
      fun_prop
    · simpa only [T, Function.update_of_ne hu] using hR u i j
  change Measurable (fun z ↦ (normalizedReplicaContraction (T z)).re)
  apply Complex.continuous_re.measurable.comp
  unfold normalizedReplicaContraction replicaContraction
  exact (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    Finset.measurable_fun_prod _ fun u _ ↦ hT u _ _).div_const _

/-- The normalized Born density using only the exterior of the support. -/
def bornSupportExteriorDensity (H : Finset V) (y : H → Fin p) (S : Finset V)
    (z : gaussianGraphSamples G D p) : ℝ≥0∞ :=
  ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H (componentExterior G S) y)

/-- Ratio of the tilted and ordinary restoration products from the exterior. -/
def bornSupportTiltRatio (H : Finset V) (y : H → Fin p) (S : Finset V)
    (z : gaussianGraphSamples G D p) : ℝ :=
  let A := gaussianGraphRows z
  let B := bornDefectRows A H y
  (partialContraction B Finset.univ / partialContraction B (componentExterior G S)) /
    (partialContraction A Finset.univ / partialContraction A (componentExterior G S))

/-- Inverse restoration ratio for the graph with just one hole inserted. -/
def bornSupportHoleRatio (K : Finset V) (a : K → Fin p) (U S : Finset V) (v : V)
    (z : gaussianGraphSamples G D p) : ℝ :=
  let F := partialContraction (bornDefectRows (gaussianGraphRows z) K a)
  F (U ∩ componentExterior G S) / F (insert v U)

theorem bornSupportTiltRatio_nonneg (H : Finset V) (y : H → Fin p) (S : Finset V)
    (z : gaussianGraphSamples G D p) : 0 ≤ bornSupportTiltRatio H y S z :=
  div_nonneg (div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _))
    (div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _))

theorem bornSupportHoleRatio_nonneg (K : Finset V) (a : K → Fin p) (U S : Finset V) (v : V)
    (z : gaussianGraphSamples G D p) : 0 ≤ bornSupportHoleRatio K a U S v z :=
  div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _)

theorem measurable_bornSupportTiltRatio (H : Finset V) (y : H → Fin p) (S : Finset V) :
    Measurable (bornSupportTiltRatio (G := G) (D := D) H y S) :=
  ((measurable_gaussianGraph_bornDefectContraction H _ y).div
    (measurable_gaussianGraph_bornDefectContraction H _ y)).div
    ((measurable_gaussianGraph_partialContraction _).div (measurable_gaussianGraph_partialContraction _))

theorem measurable_bornSupportHoleRatio (K : Finset V) (a : K → Fin p) (U S : Finset V) (v : V) :
    Measurable (bornSupportHoleRatio (G := G) (D := D) K a U S v) :=
  (measurable_gaussianGraph_bornDefectContraction K _ a).div
    (measurable_gaussianGraph_bornDefectContraction K _ a)

/-- The exterior density agrees with the full density times the inverse
restoration correction on the original probability space. -/
theorem bornSupportFullDensity_eq_ae (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset V) (y : H → Fin p) (S : Finset V) :
    (fun z : gaussianGraphSamples G D p ↦ ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y))
      =ᵐ[gaussianGraphLaw G D p] fun z ↦
        bornSupportExteriorDensity H y S z * ENNReal.ofReal (bornSupportTiltRatio H y S z) := by
  have hp₀ := (zero_lt_one.trans hp).ne'
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp,
    gaussianGraph_bornDefect_ae_pos (G := G) hD hp₀ H y] with z hA hB
  dsimp only [bornSupportExteriorDensity, bornSupportTiltRatio, bornTiltWeight]
  rw [← ENNReal.ofReal_mul (div_nonneg (hB _).le (hA _).le)]
  congr 1
  field_simp [(hA Finset.univ).ne', (hA (componentExterior G S)).ne', (hB (componentExterior G S)).ne']

/-- The absolute support term is half the absolute activity times the
two inverse restoration ratios. -/
theorem bornDefectSupportTerm_abs_eq (K : Finset V) (a : K → Fin p) (U S : Finset V) (v w : V)
    (z : gaussianGraphSamples G D p) :
    |bornDefectSupportTerm K a U S v w z| =
      (1 / 2 : ℝ) * |crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w| *
        (bornSupportHoleRatio K a U S v z * bornSupportHoleRatio K a U S w z) := by
  simp only [bornDefectSupportTerm, bornSupportHoleRatio, abs_div, abs_mul, abs_of_nonneg (partialContraction_nonneg _ _),
    pow_two, show |(1 / 2 : ℝ)| = (1 / 2 : ℝ) by norm_num, div_mul_div_comm]
  simp only [mul_div_assoc, mul_assoc]

private theorem supportExterior_eq_sdiff_closed (S : Finset V) :
    componentExterior G S = Finset.univ \ closedSupportNeighborhood G S := by
  classical
  change componentExterior G S = (closedSupportNeighborhood G S)ᶜ
  rw [← componentExterior_compl_eq_closedSupport (G := G) S, compl_compl]

theorem bornSupportExteriorDensity_measurable (H : Finset V) (y : H → Fin p) (S : Finset V) :
    Measurable (bornSupportExteriorDensity (G := G) (D := D) H y S) :=
  (measurable_gaussianGraph_bornTiltWeight H _ y).ennreal_ofReal

theorem bornSupportExteriorDensity_lintegral (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset V) (y : H → Fin p) (S : Finset V) :
    (∫⁻ z, bornSupportExteriorDensity H y S z ∂gaussianGraphLaw G D p) = 1 :=
  gaussianGraph_bornTiltWeight_lintegral hD hp H _ y

theorem bornSupportExteriorDensity_congr_off (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset V) (y : H → Fin p) (S : Finset V) (z z' : gaussianGraphSamples G D p)
    (h : ∀ u ∉ closedSupportNeighborhood G S, z u = z' u) :
    bornSupportExteriorDensity H y S z = bornSupportExteriorDensity H y S z' := by
  let W := closedSupportNeighborhood G S
  have hLoc := gaussianGraph_bornTilt_localize (G := G) (D := D) hD hp H W y
    (fun j ↦ if j = 0 then Finset.univ \ W else Finset.univ) 1 (by simp) (by simp)
  simpa only [bornSupportExteriorDensity, supportExterior_eq_sdiff_closed S, W] using
    congrArg ENNReal.ofReal (hLoc.2.2.1 z z' h)

/-- The inverse ratio and tilt power in the weighted Hölder factor are
exactly those in the simultaneous deletion recursion on the neighborhood. -/
theorem bornSupportHolderFactor_eq_deletion_ae (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (U S : Finset V) (v : V) (hv : v ∈ S)
    {q l : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) :
    (fun z : gaussianGraphSamples G D p ↦ (ENNReal.ofReal (bornSupportHoleRatio K a U S v z)) ^ q *
      (ENNReal.ofReal (bornSupportTiltRatio H y S z)) ^ l) =ᵐ[gaussianGraphLaw G D p]
    fun z ↦ bornTiltDeletionWeight H K y a (insert v U) Finset.univ (Finset.univ \ closedSupportNeighborhood G S) q l z := by
  classical
  have hE : v ∉ componentExterior G S := fun h ↦ ((mem_componentExterior G S v).mp h).1 hv
  have hEq : insert v U ∩ componentExterior G S = U ∩ componentExterior G S := by
    ext u
    by_cases hu : u = v
    · subst u
      simp [hE]
    · simp [hu]
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) hD (zero_lt_one.trans hp).ne' K a] with z hz
  rw [ENNReal.ofReal_rpow_of_nonneg (bornSupportHoleRatio_nonneg K a U S v z) hq,
    ENNReal.ofReal_rpow_of_nonneg (bornSupportTiltRatio_nonneg H y S z) hl,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (bornSupportHoleRatio_nonneg K a U S v z) _)]
  rw [← supportExterior_eq_sdiff_closed S]
  dsimp only [bornSupportHoleRatio, bornSupportTiltRatio, bornTiltDeletionWeight]
  rw [Finset.inter_univ, hEq]
  have hPos : 0 < partialContraction (bornDefectRows (gaussianGraphRows z) K a) (insert v U) /
      partialContraction (bornDefectRows (gaussianGraphRows z) K a) (U ∩ componentExterior G S) :=
    div_pos (hz _) (hz _)
  rw [Real.rpow_neg hPos.le, ← Real.inv_rpow hPos.le, inv_div]

/-- The support contribution is measurable with its original signed numerator. -/
theorem measurable_bornDefectSupportTerm (K : Finset V) (a : K → Fin p)
    (U S : Finset V) (v w : V) :
    Measurable (bornDefectSupportTerm (G := G) (D := D) K a U S v w) := by
  exact (measurable_const.mul ((measurable_bornDefectTwoHoleActivity K a U S v w).mul
    ((measurable_gaussianGraph_bornDefectContraction K (U ∩ componentExterior G S) a).pow_const 2))).div
    ((measurable_gaussianGraph_bornDefectContraction K (insert v U) a).mul
      (measurable_gaussianGraph_bornDefectContraction K (insert w U) a))

/-- The fractional Born moment of the actual connecting-support term is
controlled by its Gaussian activity moment and the two actual deletion integrals. -/
theorem bornDefectSupportTerm_fractional_lintegral_le_of_activity
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hS : S ∈ crossRatioSupports G U v w)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) {M : ℝ≥0∞}
    (hM : (∫⁻ z, ENNReal.ofReal
      (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w ^ 2)
        ∂gaussianGraphLaw G D p) ≤ M) :
    let l := 2 / (2 - s)
    let μ := gaussianGraphLaw G D p
    let E := bornSupportExteriorDensity (G := G) (D := D) H y S
    let W := closedSupportNeighborhood G S
    let B (u : V) := ∫⁻ z, E z * bornTiltDeletionWeight H K y a (insert u U) Finset.univ
      (Finset.univ \ W) (2 * s * l) l z ∂μ
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
      M ^ (s / 2) * B v ^ (1 / (2 * l)) * B w ^ (1 / (2 * l)) := by
  classical
  intro l μ E W B
  obtain ⟨hvS, hwS, _⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hl : 0 < l := div_pos (by norm_num) (by linarith)
  have hq : 0 ≤ 2 * s * l := by positivity
  let R := fun z : gaussianGraphSamples G D p ↦
    crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w
  let T := fun z ↦ ENNReal.ofReal |R z|
  let X := fun z : gaussianGraphSamples G D p ↦ ENNReal.ofReal (bornSupportHoleRatio K a U S v z)
  let Y := fun z : gaussianGraphSamples G D p ↦ ENNReal.ofReal (bornSupportHoleRatio K a U S w z)
  let Θ := fun z : gaussianGraphSamples G D p ↦ ENNReal.ofReal (bornSupportTiltRatio H y S z)
  have hInterior : ∀ x x', (∀ u ∈ W, x u = x' u) → T x = T x' := by
    intro x x' heq
    exact congrArg (fun b : ℝ ↦ ENNReal.ofReal |b|)
      (bornDefectTwoHoleActivity_congr_on K a U S v w hvS hwS x x'
        (fun u hu ↦ heq u (Finset.mem_union_left _ hu)))
  have h := gaussianGraph_bornExterior_weighted_holder W E T X Y Θ
    (bornSupportExteriorDensity_measurable H y S)
    ((continuous_abs.measurable.comp (measurable_bornDefectTwoHoleActivity K a U S v w)).ennreal_ofReal)
    ((measurable_bornSupportHoleRatio K a U S v).ennreal_ofReal)
    ((measurable_bornSupportHoleRatio K a U S w).ennreal_ofReal)
    ((measurable_bornSupportTiltRatio H y S).ennreal_ofReal)
    (bornSupportExteriorDensity_congr_off hD.ne' hp H y S) hInterior
    (bornSupportExteriorDensity_lintegral hD.ne' hp H y S) hs hs₁
  have hB (u : V) (hu : u ∈ S) :
      (∫⁻ z, E z * ((ENNReal.ofReal (bornSupportHoleRatio K a U S u z)) ^ (2 * s * l) *
        Θ z ^ l) ∂μ) = B u := by
    refine lintegral_congr_ae ?_
    filter_upwards [bornSupportHolderFactor_eq_deletion_ae hD.ne' hp H K y a U S u hu hq hl.le]
      with z hz
    exact congrArg (fun t ↦ E z * t) hz
  have hT : (∫⁻ z, T z ^ (2 : ℝ) ∂μ) ≤ M := by
    calc
      (∫⁻ z, T z ^ (2 : ℝ) ∂μ) = ∫⁻ z, ENNReal.ofReal (R z ^ 2) ∂μ := by
        apply lintegral_congr
        intro z
        dsimp [T]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
      _ ≤ _ := hM
  have hpoint (z : gaussianGraphSamples G D p) :
      ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s) ≤ T z ^ s * (X z * Y z) ^ s := by
    have hX := bornSupportHoleRatio_nonneg K a U S v z
    have hY := bornSupportHoleRatio_nonneg K a U S w z
    dsimp [T, X, Y]
    rw [← ENNReal.ofReal_mul hX, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (R z)) hs.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hX hY) hs.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg (R z)) _),
      ← Real.mul_rpow (abs_nonneg (R z)) (mul_nonneg hX hY)]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (abs_nonneg _) _ hs.le
    rw [bornDefectSupportTerm_abs_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg (R z)) (by norm_num))
      (mul_nonneg hX hY)
  have hfirst :
      (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
        ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
        ∫⁻ z, E z * (T z ^ s * (X z * Y z) ^ s * Θ z) ∂μ := by
    let f (z : gaussianGraphSamples G D p) := ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
    have hf : Measurable f :=
      ((continuous_abs.measurable.comp (measurable_bornDefectSupportTerm K a U S v w)).pow_const s).ennreal_ofReal
    change (∫⁻ z, f z ∂μ.withDensity fun x ↦
      ENNReal.ofReal (bornTiltWeight (gaussianGraphRows x) H Finset.univ y)) ≤ _
    rw [lintegral_withDensity_eq_lintegral_mul μ
      (measurable_gaussianGraph_bornTiltWeight H Finset.univ y).ennreal_ofReal hf]
    apply lintegral_mono_ae
    filter_upwards [bornSupportFullDensity_eq_ae hD.ne' hp H y S] with z hz
    change ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y) * _ ≤ _
    change ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y) = E z * Θ z at hz
    rw [hz]
    exact (mul_le_mul' le_rfl (hpoint z)).trans_eq (by ac_rfl)
  dsimp only at h
  change _ ≤ (∫⁻ z, T z ^ (2 : ℝ) ∂μ) ^ (s / 2) *
    (∫⁻ z, E z * ((ENNReal.ofReal (bornSupportHoleRatio K a U S v z)) ^ (2 * s * l) * Θ z ^ l) ∂μ) ^
      (1 / (2 * l)) *
    (∫⁻ z, E z * ((ENNReal.ofReal (bornSupportHoleRatio K a U S w z)) ^ (2 * s * l) * Θ z ^ l) ∂μ) ^
      (1 / (2 * l)) at h
  rw [hB v hvS, hB w hwS] at h
  exact hfirst.trans (h.trans (mul_le_mul' (mul_le_mul'
    (ENNReal.rpow_le_rpow hT (by positivity)) le_rfl) le_rfl))

/-- The two diagonal four-copy spin sums bound the fractional contribution
of a connecting support, including when either hole is projected. -/
theorem bornDefectSupportTerm_fractional_lintegral_le_spin
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U)
    (hS : S ∈ crossRatioSupports G U v w) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let μ := gaussianGraphLaw G D p
    let E := bornSupportExteriorDensity (G := G) (D := D) H y S
    let W := closedSupportNeighborhood G S
    let B (u : V) := ∫⁻ z, E z * bornTiltDeletionWeight H K y a (insert u U) Finset.univ
      (Finset.univ \ W) (2 * s * l) l z ∂μ
    let M := bornTwoHoleOrientationMoment G D K a S v w
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
      (ENNReal.ofReal (4 * (M 0 0 + M 1 1))) ^ (s / 2) *
        B v ^ (1 / (2 * l)) * B w ^ (1 / (2 * l)) := by
  obtain ⟨_, hwS, _, hSU⟩ := (mem_crossRatioSupports U v w S).mp hS
  exact bornDefectSupportTerm_fractional_lintegral_le_of_activity hD hp H K y a U S v w hS hs hs₁
    (crossRatioTwoHoleActivity_sq_lintegral_le_spin (zero_lt_one.trans hp).ne' hD K a U S v w
      hvw hv hwS hSU)

/-- The existing tree message specializes the same fractional support
bound when neither hole is projected. -/
theorem bornDefectSupportTerm_fractional_lintegral_le
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hvK : v ∉ K) (hwK : w ∉ K)
    (hS : S ∈ crossRatioSupports G U v w) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let μ := gaussianGraphLaw G D p
    let E := bornSupportExteriorDensity (G := G) (D := D) H y S
    let W := closedSupportNeighborhood G S
    let n (x : V) : ℕ := if x ∈ K then 1 else p
    let B (u : V) := ∫⁻ z, E z * bornTiltDeletionWeight H K y a (insert u U) Finset.univ
      (Finset.univ \ W) (2 * s * l) l z ∂μ
    (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
      ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
      (ENNReal.ofReal (8 / (p : ℝ) ^ 2 * (D : ℝ)⁻¹ ^ supportBoundaryCount G S *
        ∏ x ∈ (S.erase v).erase w, bornSupportTreeMessage D (n x) / (n x : ℝ))) ^ (s / 2) *
        B v ^ (1 / (2 * l)) * B w ^ (1 / (2 * l)) :=
  bornDefectSupportTerm_fractional_lintegral_le_of_activity hD hp H K y a U S v w hS hs hs₁
    (crossRatioTwoHoleActivity_sq_lintegral_le_sharp_tree
      (zero_lt_one.trans hp).ne' hD K a U S v w hvw hv hvK hwK hS)

end PEPSProofs.ReadoutBorn
