import PEPSProofs.BornSparseSamplingTheorem
import PEPSProofs.BornSparseSamplingBudget
import PEPSProofs.BornSparseTwoTorus

/-! The sparse Born sampler, including its implemented draw law and the
explicit uniform cost of one transcript. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass transcript)

variable {L D p : ℕ}

/-- The same rate works for the logarithmic radius and both execution branches. -/
theorem bornSparseSampling_rate_bounds (hD : 0 < D) (hp : 1 < p)
    {r : ℕ} {s t : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    let θ := bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)
    0 < θ ∧ θ < 1 ∧ -Real.log θ ≤ Real.log (p : ℝ) := by
  intro θ
  have hFloor := bornTiltCrossRatioRate_ge_inv_phys (t := t) hD hp hs hs₁ ht hc hPerc
  have hpInv : 0 < (p : ℝ)⁻¹ := by positivity
  have hθ := hpInv.trans_le hFloor
  let x := bornTiltInflatedInteriorWeight D p r s
  let x' := bornTiltReferenceWeight D p r s
  have hγ := zero_lt_one.trans_le (bornTiltMeasuredMultiplier_ge_one D p s)
  have hx : 0 < x := mul_pos (Real.rpow_pos_of_pos hγ _)
    (bornTiltInteriorWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc)
  have hsum : x + bornTiltInflatedRingWeight D p r s < 1 := by
    simpa only [x, bornTiltInflatedInteriorWeight, bornTiltInflatedRingWeight, mul_add] using hPerc
  have hxx' : x < x' := by dsimp only [x', bornTiltReferenceWeight]; linarith
  have hx' : 0 < x' := hx.trans hxx'
  have hExp : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht)
  have hθ₁ : θ < 1 := Real.rpow_lt_one (div_nonneg hx.le hx'.le) ((div_lt_one hx').mpr hxx') hExp
  have hlog := Real.log_le_log hpInv hFloor
  rw [Real.log_inv] at hlog
  exact ⟨hθ, hθ₁, by linarith only [hlog]⟩

/-- Absorb the fixed power of the bond dimension into the stated sampling
polynomial uniformly in the side length and the nonempty history length. -/
theorem bornSparseSampling_complexity_bounds {k : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hD : 0 < D) (hp : 0 < p) {β ε η : ℝ} (hβ : 0 < β) (hβp : β ≤ Real.log (p : ℝ))
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let a := 64 * Real.log D / β
    let X := ((k * p * (L * L) : ℕ) : ℝ) / (ε * η)
    1 ≤ X ∧ 0 ≤ a ∧ (D : ℝ) ^ (64 : ℕ) ≤ X ^ a := by
  intro a X
  have hpCount : p ≤ k * p * (L * L) := by
    have h₁ := Nat.mul_le_mul_right p hk
    have h₂ : k * p ≤ k * p * (L * L) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k * p) (Nat.mul_pos hL hL)
    exact (by simpa only [Nat.one_mul] using h₁ : p ≤ k * p).trans h₂
  have hεη : ε * η ≤ 1 := (mul_le_of_le_one_left hη.le hε₁).trans hη₁
  have hpX : (p : ℝ) ≤ X := (le_div_iff₀ (mul_pos hε hη)).mpr
    ((mul_le_of_le_one_right (Nat.cast_nonneg p) hεη).trans (by exact_mod_cast hpCount))
  have hX₁ : 1 ≤ X := le_trans (by exact_mod_cast hp) hpX
  have hβX : β ≤ Real.log X := hβp.trans (Real.log_le_log (by positivity) hpX)
  have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hD₁)) hβ.le
  refine ⟨hX₁, ha, ?_⟩
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hD₁),
    Real.rpow_def_of_pos (zero_lt_one.trans_le hX₁)]
  apply Real.exp_le_exp.mpr
  have hxβ := mul_le_mul_of_nonneg_left hβX ha
  have hab : a * β = 64 * Real.log D := by dsimp only [a]; field_simp [hβ.ne']
  rw [hab] at hxβ
  simpa only [Nat.cast_ofNat, mul_comm (Real.log X), mul_comm (Real.log (D : ℝ))] using hxβ

variable [NeZero L] [NeZero p]

/-- The exact fallback is selected at radius zero on tori of side at most two.
Its native TNLean contraction retains each of the labelled parallel bonds.
The execution cost is bounded for every tensor and draw. -/
theorem bornSparseSampling_smallTorus {k : ℕ} (hk : 0 < k) (e : Fin k ↪ TorusVertex L L)
    (hL : L ≤ 2) (hD : 0 < D) (hp : 1 < p) {r : ℕ} {s t ε η : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    let C := bornTiltCrossRatioLogConstant D p r s t
    let θ := bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)
    let β := -Real.log θ
    let a := 64 * Real.log D / β
    let C₁ := 24 * C / (1 - θ) ^ 2
    let X := ((k * p * (L * L) : ℕ) : ℝ) / (ε * η)
    let radius : ℕ := 0
    let μ := nativeTorusLaw L D p
    let P (z : nativeTorusSamples L D p) := nativeTorusBornMarginal (nativeTorusGaussianRows z) e
    let Run (A : NativeTorusRows L D p) (u : Fin k → unitInterval) :=
      (countedNativeSmallTorusTranscript A e u).run
    let Q (z : nativeTorusSamples L D p) (h : Fin k → Fin p) :=
      ((Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
        {u | (Run (nativeTorusGaussianRows z) u).1 = h}).toReal
    L / 2 ≤ radius + 1 ∧ (radius : ℝ) ≤ 1 + 4 / β * Real.log (C₁ * X) ∧
      1 - η ≤ μ.real {z | finiteTV (Q z) (P z) ≤ ε} ∧
      (∀ᵐ z ∂μ, ∀ h : Fin k → Fin p,
        (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
          {u | (Run (nativeTorusGaussianRows z) u).1 = h} = ENNReal.ofReal (P z h)) ∧
      ∀ (A : NativeTorusRows L D p) (u : Fin k → unitInterval),
        ((Multiplicative.toAdd (Run A u).2 : ℕ) : ℝ) ≤
          (6 * (p : ℝ) + 26) * C₁ ^ a * ((k * p * (L * L) : ℕ) : ℝ) * X ^ (2 * a) := by
  intro C θ β a C₁ X radius μ P Run Q
  have hC := bornTiltCrossRatioLogConstant_ge_one (r := r) (t := t) hD hp hs hs₁ hc
  obtain ⟨hθ, hθ₁, hβp⟩ := bornSparseSampling_rate_bounds hD hp hs hs₁ ht hc hPerc
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hθ hθ₁)
  obtain ⟨hX, ha, hDabsorb⟩ := bornSparseSampling_complexity_bounds hk (NeZero.pos L)
    hD (NeZero.pos p) hβ hβp hε hε₁.le hη hη₁.le
  change 1 ≤ X at hX
  change 0 ≤ a at ha
  change (D : ℝ) ^ (64 : ℕ) ≤ X ^ a at hDabsorb
  have hC₁ : 1 ≤ C₁ := (le_max_left _ _).trans (bornSparseSamplingRadiusFactor_le hC hθ hθ₁)
  have hLog : 0 ≤ Real.log (C₁ * X) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC₁ hX)
  have hRadius : (radius : ℝ) ≤ 1 + 4 / β * Real.log (C₁ * X) := by
    simp only [radius, Nat.cast_zero]
    positivity
  have hProbability := countedNativeSmallTorusTranscript_gaussian_probability (p := p) e hD hε.le
  change μ.real {z | finiteTV (Q z) (P z) ≤ ε} = 1 at hProbability
  refine ⟨by dsimp only [radius]; omega, hRadius, by rw [hProbability]; linarith, ?_, ?_⟩
  · filter_upwards [countedNativeSmallTorusTranscript_gaussian_ae (p := p) e hL hD] with z hz
    exact hz.1
  intro A u
  let M : ℝ := ((k * p * (L * L) : ℕ) : ℝ)
  have hCost : ((Multiplicative.toAdd (Run A u).2 : ℕ) : ℝ) ≤ 21 * M * (D : ℝ) ^ (12 : ℕ) := by
    change (((countedNativeSmallTorusTranscript A e u).run.2.toAdd : ℕ) : ℝ) ≤ _
    calc
      _ ≤ ((21 * k * p * (L * L) * D ^ 12 : ℕ) : ℝ) := by
        exact_mod_cast countedNativeSmallTorusTranscript_cost_monomial A e hL hD u
      _ = _ := by push_cast [M]; ring
  have hDpow : (D : ℝ) ^ (12 : ℕ) ≤ X ^ a := by
    exact (pow_le_pow_right₀ (by exact_mod_cast hD : (1 : ℝ) ≤ D) (by decide : 12 ≤ 64)).trans hDabsorb
  have hCpow : 1 ≤ C₁ ^ a := Real.one_le_rpow hC₁ ha
  have hXpow : 1 ≤ X ^ a := Real.one_le_rpow hX ha
  have hPrefactor : (21 : ℝ) ≤ 6 * p + 26 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  calc
    _ ≤ 21 * M * (D : ℝ) ^ (12 : ℕ) := hCost
    _ = 21 * 1 * M * ((D : ℝ) ^ (12 : ℕ) * 1) := by ring
    _ ≤ (6 * (p : ℝ) + 26) * C₁ ^ a * M * (X ^ a * X ^ a) := by gcongr
    _ = _ := by rw [show 2 * a = a + a by ring, Real.rpow_add (zero_lt_one.trans_le hX)]

variable [Fact (1 < L)] [Fact (2 < L)]

/-- Sparse-set Born sampling on the ordinary square torus of side at least
three. The output law holds almost surely under the Gaussian input, and the
cost bound holds for every tensor and every sequence of uniform draws. -/
theorem bornSparseSampling {k : ℕ} (hk : 0 < k) (e : Fin k ↪ TorusVertex L L)
    (hD : 0 < D) (hp : 1 < p) {r : ℕ} (hr : 2 ≤ r)
    (hSep : ∀ i j : Fin k, i ≠ j → r ≤ (torusGraph L L).dist (e i) (e j))
    {s t ε η : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1)
    (hc : bornTiltOrdinaryCost D p s < ⊤) (hc' : bornTiltSkippedCost D p s < ⊤)
    (hc₁ : bornTiltSharpCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    let C := bornTiltCrossRatioLogConstant D p r s t
    let θ := bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)
    let β := -Real.log θ
    let a := 64 * Real.log D / β
    let C₁ := 24 * C / (1 - θ) ^ 2
    let X := ((k * p * (L * L) : ℕ) : ℝ) / (ε * η)
    let radius := sharpSparseSamplingRadius L p k C θ ε η
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let P (z : gaussianGraphSamples (torusGraph L L) D p) :=
      sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples (torusGraph L L) D p) :=
      transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e radius i h)) k
    let Good := {z | finiteTV (P z) (Q z) ≤ ε}
    let Run (A : SquareTorusRows L D p) (u : Fin k → unitInterval) :=
      (countedSharpSparseTranscript A e radius u).run
    MeasurableSet Good ∧ 1 - η ≤ μ.real Good ∧
      (radius : ℝ) ≤ 1 + 4 / β * Real.log (C₁ * X) ∧
      (∀ᵐ z ∂μ, ∀ h : Fin k → Fin p,
        (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
          {u | (Run (gaussianGraphRows z) u).1 = h} = ENNReal.ofReal (Q z h)) ∧
      ∀ (A : SquareTorusRows L D p) (u : Fin k → unitInterval),
        ((Multiplicative.toAdd (Run A u).2 : ℕ) : ℝ) ≤
          (6 * (p : ℝ) + 26) * C₁ ^ a * ((k * p * (L * L) : ℕ) : ℝ) * X ^ (2 * a) := by
  classical
  intro C θ β a C₁ X radius μ P Q Good Run
  have hC₁ : 1 ≤ C := bornTiltCrossRatioLogConstant_ge_one (r := r) (t := t) hD hp hs hs₁ hc
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  obtain ⟨hθ, hθ₁, hβp⟩ := bornSparseSampling_rate_bounds hD hp hs hs₁ ht hc hPerc
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hθ hθ₁)
  obtain ⟨hX₁, _, hDabsorb⟩ := bornSparseSampling_complexity_bounds hk (NeZero.pos L)
    hD (NeZero.pos p) hβ hβp hε hε₁.le hη hη₁.le
  have hX : 0 < X := zero_lt_one.trans_le hX₁
  have hF := bornSparseSamplingRadiusFactor_le hC₁ hθ hθ₁
  have hF₁ : 1 ≤ prefixRadiusFactor C β := le_max_left _ _
  have hFail : μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η :=
    bornSparseSampling_probability e hD hp hr hSep hs hs₁ ht hε hη hc hc' hc₁ hPerc
  have hMeas : MeasurableSet Good :=
    measurableSet_le (measurable_bornSparseSamplingTV e radius) measurable_const
  have hSuccess : 1 - η ≤ μ.real Good := bornSparseSampling_good_measure_ge e radius ε η hFail
  have hRad := sharpSparseSamplingRadius_le_log (L := L) hk (NeZero.pos p) hC hθ hθ₁ hε hε₁.le hη hη₁.le
  have hRadius : (radius : ℝ) ≤ 1 + 4 / β * Real.log (C₁ * X) := by
    have hR₁ : (radius : ℝ) ≤ 1 + 4 / β * Real.log (prefixRadiusFactor C β * X) := by
      simpa only [X, mul_div_assoc] using hRad
    have hL := Real.log_le_log (mul_pos (zero_lt_one.trans_le hF₁) hX)
      (mul_le_mul_of_nonneg_right hF hX.le)
    exact hR₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL (by positivity)))
  refine ⟨hMeas, hSuccess, hRadius, ?_, ?_⟩
  · have hAll : ∀ᵐ z ∂μ, ∀ H y U,
        0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
      apply ae_all_iff.mpr
      intro H
      exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hD.ne' (NeZero.ne p) H y
    filter_upwards [hAll] with z hz
    exact fun h ↦ countedSharpSparseTranscript_law (gaussianGraphRows z) e radius h hD.ne' hr hSep hz
  intro A u
  have hD₂ : 2 ≤ D := two_le_bondDim_of_bornTiltCondition hD hp hs hs₁ hc hPerc
  change (D : ℝ) ^ (64 : ℕ) ≤ X ^ a at hDabsorb
  have hC₁max : max 1 C₁ = C₁ := max_eq_right (hF₁.trans hF)
  have hCount := countedSharpSparseTranscript_polynomial hk A e u hD₂ hC hθ hθ₁ hε hε₁.le hη hη₁.le
  change (((Multiplicative.toAdd (Run A u).2) : ℕ) : ℝ) ≤
    (6 * (p : ℝ) + 26) * (D : ℝ) ^ (64 : ℕ) * (max 1 C₁) ^ a * ((k * p * (L * L) : ℕ) : ℝ) *
      X ^ a at hCount
  rw [hC₁max] at hCount
  refine hCount.trans ?_
  calc
    _ ≤ (6 * (p : ℝ) + 26) * X ^ a * C₁ ^ a * ((k * p * (L * L) : ℕ) : ℝ) * X ^ a := by gcongr
    _ = _ := by
      rw [show 2 * a = a + a by ring, Real.rpow_add hX]
      ring

/-- The empty history has its unique output with probability one and costs
no operations for any input. There is no radius or logarithmic bound to evaluate. -/
theorem bornSparseSampling_empty (e : Fin 0 ↪ TorusVertex L L) (hD : 0 < D) :
    (∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p,
      ∀ h : Fin 0 → Fin p,
        sharpOrderedHistoryMass (gaussianGraphRows z) e h = 1 ∧
        (Measure.pi fun _ : Fin 0 ↦ (volume : Measure unitInterval))
          {u | (countedSharpSparseTranscript (gaussianGraphRows z) e 0 u).run.1 = h} = 1) ∧
    ∀ (A : SquareTorusRows L D p) (u : Fin 0 → unitInterval),
      (countedSharpSparseTranscript A e 0 u).run.2.toAdd = 0 := by
  refine ⟨?_, fun _ _ ↦ rfl⟩
  have hAll : ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p,
      ∀ H y U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    apply ae_all_iff.mpr
    intro H
    exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hD.ne' (NeZero.ne p) H y
  filter_upwards [hAll] with z hz
  intro h
  have he : sharpOrderedPrefix e (Nat.le_refl 0) = e := by
    apply Function.Embedding.ext
    intro i
    exact Fin.elim0 i
  have hm := (transcript_sharpOrderedWeight (n := 0) (gaussianGraphRows z)
    (NeZero.ne p) e le_rfl h fun H y ↦ hz H y Finset.univ).symm
  rw [he] at hm
  refine ⟨hm, ?_⟩
  have hSet : {u | (countedSharpSparseTranscript (gaussianGraphRows z) e 0 u).run.1 = h} =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  rw [hSet, Measure.pi_univ]
  simp

end PEPSProofs.ReadoutBorn
