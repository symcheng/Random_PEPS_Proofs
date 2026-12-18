import PEPSProofs.FullFrontier
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! The norm algorithm and the passage from a first-moment bound to the
fractional moment in `fd:thm:toruscontours`. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs.FrontierFive

private theorem integral_rpow_le_rpow_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hpos : ∀ x, 0 ≤ f x) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    (∫ x, f x ^ s ∂μ) ≤ (∫ x, f x ∂μ) ^ s := by
  have hc := Real.continuous_rpow_const hs
  have hG := hc.measurable.comp_aemeasurable hf.aemeasurable
  have hi : Integrable ((fun y : ℝ ↦ y ^ s) ∘ f) μ := by
    apply (hf.add (integrable_const 1)).mono_nonneg hG.aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ Real.rpow_nonneg (hpos x) _
    · apply ae_of_all _
      intro x
      change f x ^ s ≤ f x + 1
      by_cases h : f x ≤ 1
      · exact (Real.rpow_le_one (hpos x) h hs).trans (le_add_of_nonneg_left (hpos x))
      · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hs₁).trans_eq (Real.rpow_one _)).trans
          (le_add_of_nonneg_right zero_le_one)
  exact (Real.concaveOn_rpow hs hs₁).le_map_integral hc.continuousOn isClosed_Ici
    (ae_of_all _ hpos) hf hi

/-- The first absolute moment of the cross-ratio controls the manuscript's
fractional moment, with the rate raised to `999/1000`. -/
theorem torusContour_fractional_of_first_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Q : Ω → ℝ) (hInt : Integrable (fun x ↦ |Q x - 1|) μ)
    {C r ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hr₁ : r ≤ 1) (d : ℕ)
    (hρ : r ^ (999 / 2000 : ℝ) ≤ ρ)
    (hMean : ((∫ x, |Q x - 1| ∂μ) + ∫ x, |Real.log (Q x)| ∂μ) ≤ C * r ^ ((d : ℝ) / 2)) :
    max (∫ x, |Q x - 1| ^ (999 / 1000 : ℝ) ∂μ) (∫ x, |Real.log (Q x)| ∂μ) ≤
      (C + C ^ (999 / 1000 : ℝ)) * ρ ^ d := by
  let s := (999 / 1000 : ℝ)
  have hs : 0 ≤ s := by norm_num [s]
  have hs₁ : s ≤ 1 := by norm_num [s]
  have hzero : 0 ≤ ∫ x, |Q x - 1| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hlogzero : 0 ≤ ∫ x, |Real.log (Q x)| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hfirst := (le_add_of_nonneg_right hlogzero).trans hMean
  have hlog := (le_add_of_nonneg_left hzero).trans hMean
  have hpow (t : ℝ) : (r ^ t) ^ d = r ^ ((d : ℝ) * t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm t]
  have hρpow : (r ^ (999 / 2000 : ℝ)) ^ d ≤ ρ ^ d := pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) hρ _
  have hsum : 0 ≤ C ^ s := Real.rpow_nonneg hC _
  apply max_le
  · change (∫ x, |Q x - 1| ^ s ∂μ) ≤ (C + C ^ s) * ρ ^ d
    calc
      _ ≤ (∫ x, |Q x - 1| ∂μ) ^ s := integral_rpow_le_rpow_integral hInt (fun _ ↦ abs_nonneg _) hs hs₁
      _ ≤ (C * r ^ ((d : ℝ) / 2)) ^ s := Real.rpow_le_rpow hzero hfirst hs
      _ = C ^ s * (r ^ (999 / 2000 : ℝ)) ^ d := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le, hpow]
        congr 2
        dsimp only [s]
        ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC) hρpow (pow_nonneg (Real.rpow_nonneg hr.le _) _) (add_nonneg hC hsum)
  · have hbase : r ^ ((d : ℝ) / 2) ≤ ρ ^ d := by
      calc
        _ ≤ r ^ ((d : ℝ) * (999 / 2000)) :=
          Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
        _ = (r ^ (999 / 2000 : ℝ)) ^ d := (hpow _).symm
        _ ≤ _ := hρpow
    exact hlog.trans (mul_le_mul (le_add_of_nonneg_right hsum) hbase (Real.rpow_nonneg hr.le _) (add_nonneg hC hsum))

/-- The deterministic arithmetic bound and relative error guarantee on the
original Gaussian torus, with one exponent at each fixed bond dimension. -/
def TorusContourRelativeNorm (D : ℕ) : Prop :=
    ∃ cD : ℝ, 0 < cD ∧ ∀ (L : ℕ) (_hL : 3 ≤ L),
      letI : NeZero L := ⟨by omega⟩
      letI : Fact (1 < L) := ⟨by omega⟩
      letI : Fact (2 < L) := ⟨by omega⟩
      ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
        ∃ evaluate : SquareTorusRows L D 2 → Arithmetic ℝ,
          Circuit.NormEval evaluate ∧
          (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ (L * L : ℕ) * (((L * L : ℕ) : ℝ) / (ε * η)) ^ cD) ∧
          (gaussianGraphLaw (torusGraph L L) D 2).real {x |
            ε < |(evaluate (gaussianGraphRows x)).run.1 / graphSquaredNorm (gaussianGraphRows x) - 1|} ≤ η

/-- The prefactor of the counted algorithm is absorbed using `N ≥ 9`. -/
theorem torusContour_relativeNorm (D : ℕ) (hD : 5 ≤ D) : TorusContourRelativeNorm D := by
  let C := fullExteriorConstant D 1
  let β := fullExteriorExponent D
  let t := 64 * Real.log D / β
  let A := (39 : ℝ) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor (2 * C) β ^ t
  let a := Real.log (max 1 A) / Real.log 9
  have hβ : 0 < β := fullExteriorExponent_pos D
  have hC : 0 < C := fullExteriorConstant_pos D 1
  have hDpos : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have ht : 0 < t := div_pos (mul_pos (by norm_num) (Real.log_pos hDpos)) hβ
  have hA : 0 < max 1 A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (by norm_num))
  refine ⟨2 * t + a, by positivity, ?_⟩
  intro L hL
  let _ : NeZero L := ⟨by omega⟩
  let _ : Fact (1 < L) := ⟨by omega⟩
  let _ : Fact (2 < L) := ⟨by omega⟩
  intro ε η hε hε₁ hη hη₁
  let G := torusGraph L L
  let N := L * L
  let X := (N : ℝ) / (ε * η)
  have hν : (9 : ℝ) ≤ N := by exact_mod_cast Nat.mul_le_mul hL hL
  have hX : (9 : ℝ) ≤ X := hν.trans (by
    apply (le_div_iff₀ (mul_pos hε hη)).2
    calc
      (N : ℝ) * (ε * η) ≤ (N : ℝ) * η := by
        gcongr
        exact mul_le_of_le_one_left hη.le hε₁.le
      _ ≤ (N : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg N) hη₁.le)
  have h9 : (9 : ℝ) ^ a = max 1 A := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num : 1 < (9 : ℝ))).ne', Real.exp_log hA]
  have hAx : A ≤ X ^ a := (le_max_right _ _).trans (h9 ▸ Real.rpow_le_rpow (by norm_num) hX ha)
  have hlocal : FixedExteriorDecay G D 2 1 C β :=
    fullObservables_fixedExteriorDecay (Or.inl ⟨rfl, hD⟩) torus_degree_four 1
  obtain ⟨evaluate, hcircuit, hcost, hprob⟩ :=
    norm_of_exteriorDecay (by omega) (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) hC hβ hε hε₁ hη hη₁ hlocal
  refine ⟨evaluate, hcircuit, fun T ↦ (hcost T).trans ?_, ?_⟩
  · have hf : uniformNormCostBound N D 2 C β ε η = A * N * X ^ (2 * t) := by
      norm_num [uniformNormCostBound, X, A, t]
    change uniformNormCostBound N D 2 C β ε η ≤ (N : ℝ) * X ^ (2 * t + a)
    rw [hf]
    calc
      _ ≤ X ^ a * N * X ^ (2 * t) := by gcongr
      _ = _ := by rw [Real.rpow_add ((by norm_num : (0 : ℝ) < 9).trans_le hX)]; ring
  · have heq : {x | ε < |(evaluate (gaussianGraphRows x)).run.1 / graphSquaredNorm (gaussianGraphRows x) - 1|}
        =ᵐ[gaussianGraphLaw G D 2] {x | ε * graphSquaredNorm (gaussianGraphRows x) <
          |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)|} := by
      filter_upwards [gaussianGraph_squaredNorm_ae_pos (L := L) (D := D) (p := 2)
        (by decide : 1 < 2) (by omega : D ≠ 0)] with x hx
      let Z := graphSquaredNorm (gaussianGraphRows x)
      let v := (evaluate (gaussianGraphRows x)).run.1
      have hZ : 0 < Z := hx
      change (ε < |v / Z - 1|) = (ε * Z < |v - Z|)
      rw [div_sub_one hZ.ne', abs_div, abs_of_pos hZ, lt_div_iff₀ hZ]
    rw [measureReal_congr heq]
    exact hprob

end PEPSProofs.FrontierFive
