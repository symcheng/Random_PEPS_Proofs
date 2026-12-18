import PEPSProofs.BornSparseHistoryEstimate
import PEPSProofs.ProjectedFillLaw
import PEPSProofs.TorusPrefixTheorem
import PEPSProofs.TorusSmall

/-! Deterministic relative approximation of a fixed projected Born weight
and its normalized probability, conditional on fixed-profile decay. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure run_vectorOfFnM)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open TorusArithmetic (scalarOp dot run_dot materialize run_materialize torusEstimateCount
  torusEstimateCount_le torusActivityCount)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev BathSites (L : ℕ) := TorusVertex L L
private abbrev BathSamples (L D p : ℕ) [NeZero L] [Fact (1 < L)] :=
  gaussianGraphSamples (torusGraph L L) D p

/-- The two-hole cross-ratio on a fixed profile of physical rows. -/
def denseBathCrossRatio (A : SquareTorusRows L D p) (U : Finset (BathSites L))
    (v w : BathSites L) : ℝ :=
  let F := partialContraction A
  F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U))

/-- The original-law decay input for a fixed family of projected rows. -/
def DenseBathFixedProfileDecay (A : BathSamples L D p → SquareTorusRows L D p)
    (C β : ℝ) : Prop :=
  ∀ U : Finset (BathSites L), ∀ v w : BathSites L, v ≠ w → v ∉ U → w ∉ U →
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let M (z : BathSamples L D p) := |Real.log (denseBathCrossRatio (A z) U v w)|
    Integrable M μ ∧ (∫ z, M z ∂μ) ≤ C * Real.exp (-β * (torusGraph L L).dist v w)

omit [Fact (2 < L)] in
private theorem denseBath_prefixError_le (A : SquareTorusRows L D p)
    (i : Fin (L * L)) (r : ℕ) (hA : ∀ U, partialContraction A U ≠ 0) :
    |Real.log (torusLocalRatio A i r) - Real.log (torusPrefixRatio A i)| ≤
      ∑ j : Fin (L * L),
        if (rowMajorIndex L).symm j ∈ bornSparseOmittedSites ∅ i r then
          |Real.log (denseBathCrossRatio A (bornSparseOmittedPrefix ∅ i r j)
            ((rowMajorIndex L).symm i) ((rowMajorIndex L).symm j))| else 0 := by
  let y : (∅ : Finset (BathSites L)) → Fin p := fun v ↦
    (Finset.notMem_empty v.1 v.2).elim
  have hRows : bornDefectRows A ∅ y = A := by
    funext v s q
    simp [bornDefectRows]
  have h := bornSharpOrderedLocalRatio_log_abs_le_crossRatios A ∅ y i r
    (Finset.notMem_empty _) (by simpa only [hRows] using hA)
  simpa [bornSharpOrderedLocalRatio, bornSharpOrderedRatio, bornSparseOrderedLocalMask,
    bornSparseOrderedMask, torusLocalRatio, torusPrefixRatio, bornSharpOrderedTailCrossRatio,
    denseBathCrossRatio, hRows] using h

omit [Fact (2 < L)] in
/-- A uniform log-error bound for omitted sites controls the integrated
single-prefix error, under any law with almost surely positive contractions. -/
theorem denseBath_prefixError_integral_le_of_decay (μ : Measure (BathSamples L D p))
    (A : BathSamples L D p → SquareTorusRows L D p)
    (hA : ∀ᵐ x ∂μ, ∀ U, 0 < partialContraction (A x) U)
    (hM : ∀ U, Measurable fun x ↦ partialContraction (A x) U)
    (i : Fin (L * L)) (r : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hDecay : ∀ (U : Finset (BathSites L)) (v w : BathSites L), v ≠ w → v ∉ U → w ∉ U →
      r < (torusGraph L L).dist v w →
      let M (x : BathSamples L D p) := |Real.log (denseBathCrossRatio (A x) U v w)|
      Integrable M μ ∧ (∫ x, M x ∂μ) ≤ B) :
    let E (x : BathSamples L D p) :=
      |Real.log (torusLocalRatio (A x) i r) - Real.log (torusPrefixRatio (A x) i)|
    Integrable E μ ∧ (∫ x, E x ∂μ) ≤ (L * L : ℕ) * B := by
  intro E
  let N := L * L
  let v (j : Fin N) := (rowMajorIndex L).symm j
  let omitted := bornSparseOmittedSites ∅ i r
  let T (j : Fin N) (x : BathSamples L D p) :=
    if v j ∈ omitted then
      |Real.log (denseBathCrossRatio (A x) (bornSparseOmittedPrefix ∅ i r j) (v i) (v j))|
    else 0
  have hT (j : Fin N) : Integrable (T j) μ ∧ (∫ x, T j x ∂μ) ≤ B := by
    by_cases hj : v j ∈ omitted
    · obtain ⟨hne, hiU, hjU, _, _⟩ :=
        bornSparseOmittedPrefix_holes ∅ i j r (Finset.notMem_empty _) hj
      obtain ⟨hInt, hbound⟩ := hDecay (bornSparseOmittedPrefix ∅ i r j) (v i) (v j) hne hiU hjU
        (bornSparseOmitted_dist_lt ∅ i j r hj)
      exact ⟨by simpa only [T, hj, ite_true] using hInt,
        by simpa only [T, hj, ite_true] using hbound⟩
    · simp only [T, hj, ite_false, integral_zero]
      exact ⟨integrable_zero _ _ _, hB⟩
  have hSum : Integrable (fun x ↦ ∑ j, T j x) μ :=
    integrable_finsetSum _ (fun j _ ↦ (hT j).1)
  have hdom : ∀ᵐ x ∂μ, E x ≤ ∑ j, T j x := by
    filter_upwards [hA] with x hx
    exact denseBath_prefixError_le (A x) i r (fun U ↦ (hx U).ne')
  have hE : Measurable E := continuous_abs.measurable.comp
    (((hM _).div (hM _)).log.sub ((hM _).div (hM _)).log)
  have hInt := hSum.mono_nonneg hE.aestronglyMeasurable (ae_of_all _ fun _ ↦ abs_nonneg _) hdom
  refine ⟨hInt, (integral_mono_ae hInt hSum hdom).trans ?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ (hT j).1)]
  calc
    _ ≤ ∑ _j : Fin N, B := Finset.sum_le_sum (fun j _ ↦ (hT j).2)
    _ = _ := by simp [N, mul_assoc]

omit [Fact (2 < L)] in
private theorem denseBath_prefixError_integral_le (A : BathSamples L D p → SquareTorusRows L D p)
    (hA : ∀ᵐ x ∂gaussianGraphLaw (torusGraph L L) D p, ∀ U, 0 < partialContraction (A x) U)
    (hM : ∀ U, Measurable fun x ↦ partialContraction (A x) U)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hDecay : DenseBathFixedProfileDecay A C β)
    (i : Fin (L * L)) (r : ℕ) :
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let E (x : BathSamples L D p) :=
      |Real.log (torusLocalRatio (A x) i r) - Real.log (torusPrefixRatio (A x) i)|
    Integrable E μ ∧ (∫ x, E x ∂μ) ≤ (L * L : ℕ) * C * Real.exp (-β * r) := by
  intro μ E
  rw [mul_assoc]
  refine denseBath_prefixError_integral_le_of_decay μ A hA hM i r (mul_nonneg hC (Real.exp_nonneg _)) ?_
  intro U v w hne hv hw hd
  have hd' : (r : ℝ) ≤ (torusGraph L L).dist v w := by exact_mod_cast hd.le
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd' (neg_nonpos.mpr hβ))
  obtain ⟨hInt, hBound⟩ := hDecay U v w hne hv hw
  exact ⟨hInt, hBound.trans (mul_le_mul_of_nonneg_left hexp hC)⟩

omit [Fact (2 < L)] in
private theorem denseBath_profile_probability (A : BathSamples L D p → SquareTorusRows L D p)
    (hA : ∀ᵐ x ∂gaussianGraphLaw (torusGraph L L) D p, ∀ U, 0 < partialContraction (A x) U)
    (hM : ∀ U, Measurable fun x ↦ partialContraction (A x) U)
    (hD : 0 < D) (hp : 0 < p) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η)
    (hDecay : DenseBathFixedProfileDecay A C β) :
    let r := prefixRadius ((L * L) * (L * L)) C β ε η
    (gaussianGraphLaw (torusGraph L L) D p).real
      {x | |torusPrefixEstimate (A x) r - torusFullWeight (A x)| > ε * torusFullWeight (A x)} ≤ η := by
  let N := L * L
  let K : ℝ := (N : ℝ) * C
  have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hK : 0 < K := mul_pos (by exact_mod_cast hN) hC
  have hR : prefixRadius (N * N) C β ε η = prefixRadius N K β ε η := by
    unfold prefixRadius K
    push_cast
    rw [mul_assoc (N : ℝ) (N : ℝ) C]
  dsimp only
  rw [show prefixRadius ((L * L) * (L * L)) C β ε η = prefixRadius N K β ε η from hR]
  apply torusPrefixEstimate_probability_reduction _ A hD hp hK hβ hε hη hA
  intro r _ i
  obtain ⟨hInt, hBound⟩ := denseBath_prefixError_integral_le A hA hM hC.le hβ.le hDecay i r
  refine ⟨hInt, hBound.trans ?_⟩
  have hr : (0 : ℝ) ≤ r := by positivity
  have hfactor : (1 : ℝ) ≤ 4 * (r : ℝ) + 4 := by linarith
  change K * Real.exp (-β * r) ≤ K * ((4 * (r : ℝ) + 4) * Real.exp (-β * r))
  nth_rewrite 1 [← one_mul (Real.exp (-β * r))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)) hK.le

variable [NeZero p]

private def denseBathProjectionEntry (a φ : Fin p → ℂ) : Arithmetic ℂ := do
  let bra ← Vector.ofFnM fun s => scalarOp (fun z _ => star z) (φ s) 0
  dot (fun s => bra[s.val]) a

omit [NeZero p] in
private theorem run_denseBathProjectionEntry (a φ : Fin p → ℂ) :
    (denseBathProjectionEntry a φ).run = (∑ s, star (φ s) * a s, Multiplicative.ofAdd (3 * p)) := by
  have h := run_vectorOfFnM (fun s => scalarOp (fun z _ => star z) (φ s) 0)
    (fun s => star (φ s)) (D := p) (c := 1) (fun _ => rfl)
  rw [denseBathProjectionEntry, run_bind, h]
  simp only [Vector.getElem_ofFn, run_dot]
  congr 1
  change p * 1 + 2 * p = 3 * p
  omega

private def denseBathProjectionArithmetic (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ) : Arithmetic (SquareTorusRows L D p) := do
  let collapsed ← materialize fun q : c.removed × TorusLegs (Fin D) =>
    denseBathProjectionEntry (fun s => A q.1.1 s ((nativeTorusSiteIndexEquiv q.1.1).symm q.2)) (φ q.1)
  pure fun v s i => if hv : v ∈ c.removed then
    if s = 0 then collapsed (⟨v, hv⟩, nativeTorusSiteIndexEquiv v i) else 0
  else A v s i

private theorem run_denseBathProjectionArithmetic (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ) :
    (denseBathProjectionArithmetic c A φ).run =
      (c.projectedSiteRows A φ, Multiplicative.ofAdd (c.removed.card * D ^ 4 * (3 * p))) := by
  let value (q : c.removed × TorusLegs (Fin D)) :=
    ∑ s, star (φ q.1 s) * A q.1.1 s ((nativeTorusSiteIndexEquiv q.1.1).symm q.2)
  have h := run_materialize _ value fun q => run_denseBathProjectionEntry _ _
  rw [denseBathProjectionArithmetic, run_bind, h, run_pure]
  apply Prod.ext
  · funext v s i
    by_cases hv : v ∈ c.removed <;> simp [Cut.projectedSiteRows, value, hv]
  · change Fintype.card (c.removed × TorusLegs (Fin D)) * (3 * p) + 0 =
      c.removed.card * D ^ 4 * (3 * p)
    simp only [Nat.add_zero, TorusLegs, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    ring

/-- Compute the projected norm and observed-outcome probability on the same
input. The projected rows are materialized once before the two sweeps. -/
def denseBathNormApproxArithmetic (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    {r : ℕ} (hr : 0 < r) : Arithmetic (ℝ × ℝ) := do
  let B ← denseBathProjectionArithmetic c A φ
  let num ← torusPrefixArithmetic B hr
  let den ← torusPrefixArithmetic A hr
  WriterT.mk ((num, num / den), Multiplicative.ofAdd 1)

def denseBathNormApproxCount (L D p m r : ℕ) : ℕ :=
  m * D ^ 4 * (3 * p) + 2 * torusEstimateCount L D p r
    (2 * torusActivityCount (2 * r + 3) D p + 1) + 1

/-- The actual deterministic computation uses the two proved prefix products. -/
theorem run_denseBathNormApproxArithmetic (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ) (hD : D ≠ 0)
    {r : ℕ} (hr : 0 < r) :
    (denseBathNormApproxArithmetic c A φ hr).run =
      ((torusPrefixEstimate (c.projectedSiteRows A φ) r,
        torusPrefixEstimate (c.projectedSiteRows A φ) r / torusPrefixEstimate A r),
        Multiplicative.ofAdd (denseBathNormApproxCount L D p c.removed.card r)) := by
  simp only [denseBathNormApproxArithmetic, run_bind, run_denseBathProjectionArithmetic,
    run_torusPrefixArithmetic _ hD hr, WriterT.run_mk]
  refine Prod.ext (by rfl) ?_
  let prep := c.removed.card * D ^ 4 * (3 * p)
  let count := torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1)
  change prep + (count + (count + 1)) = prep + 2 * count + 1
  omega

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p] in
private theorem denseBathNormApproxCount_le (hL : 0 < L) (hD : 2 ≤ D)
    {m r : ℕ} (hm : m ≤ L * L) :
    denseBathNormApproxCount L D p m r ≤ (15 * p + 55) * (L * L) * D ^ (32 * r + 32) := by
  let B := D ^ (32 * r + 32)
  let N := L * L
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hN : 1 ≤ N := Nat.mul_pos hL hL
  have hD4 : D ^ 4 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hPrep : m * D ^ 4 * (3 * p) ≤ 3 * p * N * B := by
    calc
      _ ≤ N * B * (3 * p) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hD4)
      _ = _ := by ring
  have h1 : 1 ≤ N * B := Nat.mul_pos hN hB
  unfold denseBathNormApproxCount
  calc
    _ ≤ 3 * p * N * B + 2 * ((6 * p + 27) * N * B) + N * B :=
      Nat.add_le_add (Nat.add_le_add hPrep
        (Nat.mul_le_mul_left _ (torusEstimateCount_le hL hD r))) h1
    _ = _ := by ring

private theorem denseBath_ratio_relative {n z n' z' ε : ℝ}
    (hn : 0 < n) (hz : 0 < z) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hnum : |n' - n| ≤ ε / 4 * n) (hden : |z' - z| ≤ ε / 4 * z) :
    |n' / z' - n / z| ≤ ε * (n / z) := by
  have hδ : ε / 4 ≤ 1 / 2 := by linarith
  have hδz := mul_le_mul_of_nonneg_right hδ hz.le
  have hzlarge : z / 2 ≤ z' := by
    have hneg := (abs_le.mp hden).1
    linarith
  have hz' : 0 < z' := (half_pos hz).trans_le hzlarge
  have hIdentity : n' / z' - n / z = (n' * z - n * z') / (z' * z) := by
    field_simp
  have hnumerator : |n' * z - n * z'| ≤ ε * n * z' := by
    have hsplit : n' * z - n * z' = (n' - n) * z - n * (z' - z) := by ring
    rw [hsplit]
    calc
      _ ≤ |(n' - n) * z| + |n * (z' - z)| := abs_sub _ _
      _ ≤ ε / 4 * n * z + n * (ε / 4 * z) := by
        rw [abs_mul, abs_mul, abs_of_pos hz, abs_of_pos hn]
        exact add_le_add (mul_le_mul_of_nonneg_right hnum hz.le) (mul_le_mul_of_nonneg_left hden hn.le)
      _ = ε * n * (z / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hzlarge (mul_nonneg hε.le hn.le)
  rw [hIdentity, abs_div, abs_of_pos (mul_pos hz' hz)]
  refine (div_le_iff₀ (mul_pos hz' hz)).2 (hnumerator.trans_eq ?_)
  field_simp

omit [Fact (2 < L)] [NeZero p] in
theorem measurable_torusPrefixEstimate_of (A : BathSamples L D p → SquareTorusRows L D p)
    (hM : ∀ U, Measurable fun x ↦ partialContraction (A x) U) (r : ℕ) :
    Measurable (fun x ↦ torusPrefixEstimate (A x) r) := by
  unfold torusPrefixEstimate
  split
  · exact (Finset.measurable_fun_prod _ (fun _ _ ↦ (hM _).div (hM _))).const_mul _
  · exact (hM _).const_mul _

/-- The selected vertices are an arbitrary prescribed measurement set. -/
def denseBathMeasurementCut (X : Finset (BathSites L)) : Cut (torusGraph L L) :=
  ⟨X, ∅, by simp⟩

/-- The prescribed product-projector weight and the ordinary norm are both
estimated at the same radius. Only the fixed-profile cross-ratio decay is
assumed; the estimate and its cost are counted on the original Gaussian input. -/
theorem denseBathNormApproximation (X : Finset (BathSites L))
    (φ : X → Fin p → ℂ) (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1)
    (hD : 2 ≤ D) (hp : 2 ≤ p) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε < 1)
    (hη : 0 < η) (hη₁ : η < 1)
    (hTrace : DenseBathFixedProfileDecay (gaussianGraphRows (G := torusGraph L L) (D := D) (p := p)) C β)
    (hProject : DenseBathFixedProfileDecay ((denseBathMeasurementCut X).projectedGaussianRows (D := D) φ) C β) :
    let c := denseBathMeasurementCut X
    let N := L * L
    let δ := ε / 4
    let q := η / 2
    let r := prefixRadius (N * N) C β δ q
    let a := 64 * Real.log D / β
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let Run (A : SquareTorusRows L D p) :=
      (denseBathNormApproxArithmetic c A φ (prefixRadius_pos (N * N) C β δ q)).run
    let Z (A : SquareTorusRows L D p) := graphSquaredNorm A
    let ZX (A : SquareTorusRows L D p) := projectedStateNorm (c.cutWavefunction A) φ
    let Good := {x : BathSamples L D p |
      let A := gaussianGraphRows x
      |(Run A).1.1 - ZX A| ≤ ε * ZX A ∧
      |(Run A).1.2 - ZX A / Z A| ≤ ε * (ZX A / Z A)}
    MeasurableSet Good ∧ 1 - η ≤ μ.real Good ∧
      (r : ℝ) ≤ 1 + 2 / β * Real.log (prefixRadiusFactor C β * (N * N : ℕ) / (δ * q)) ∧
      ∀ A, ((Run A).2.toAdd : ℝ) ≤
        ((15 * p + 55) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
          N * (((N * N : ℕ) : ℝ) / (δ * q)) ^ a := by
  intro c N δ q r a μ Run Z ZX Good
  have hLp := NeZero.pos L
  have hN : 0 < N := Nat.mul_pos hLp hLp
  have hD' : 0 < D := by omega
  have hp' : 0 < p := by omega
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hq : 0 < q := div_pos hη (by norm_num)
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  have hX (A : SquareTorusRows L D p) :
      torusFullWeight (c.projectedSiteRows A φ) = ZX A := by
    rw [torusFullWeight_eq_graphSquaredNorm _ hp'.ne' hD'.ne']
    exact c.graphSquaredNorm_projectedSiteRows A φ
  have hZ (A : SquareTorusRows L D p) : torusFullWeight A = Z A :=
    torusFullWeight_eq_graphSquaredNorm A hp'.ne' hD'.ne'
  have hA := gaussianGraph_partialContraction_ae_pos (G := torusGraph L L) (D := D) hD'.ne'
    (by omega : 1 < p)
  have hB := c.projectedGaussianPartialContraction_ae_pos (D := D) φ hφ hD'.ne'
  let project (x : BathSamples L D p) := c.projectedGaussianRows (D := D) φ x
  let trace (x : BathSamples L D p) := gaussianGraphRows x
  have hMA U : Measurable (fun x ↦ partialContraction (trace x) U) :=
    measurable_gaussianGraph_partialContraction U
  have hMB U : Measurable (fun x ↦ partialContraction (project x) U) :=
    c.measurable_projectedGaussianPartialContraction φ U
  let B₁ := {x | |torusPrefixEstimate (project x) r - torusFullWeight (project x)| >
    δ * torusFullWeight (project x)}
  let B₂ := {x | |torusPrefixEstimate (trace x) r - torusFullWeight (trace x)| >
    δ * torusFullWeight (trace x)}
  have h₁ : μ.real B₁ ≤ q :=
    denseBath_profile_probability project hB hMB hD' hp' hC hβ hδ hq hProject
  have h₂ : μ.real B₂ ≤ q :=
    denseBath_profile_probability trace hA hMA hD' hp' hC hβ hδ hq hTrace
  have hvalue (x : BathSamples L D p) : (Run (trace x)).1 =
      (torusPrefixEstimate (project x) r, torusPrefixEstimate (project x) r / torusPrefixEstimate (trace x) r) :=
    congrArg Prod.fst (run_denseBathNormApproxArithmetic c (trace x) φ hD'.ne'
      (prefixRadius_pos (N * N) C β δ q))
  have hZmeas : Measurable (fun x ↦ Z (trace x)) := by
    simp_rw [← hZ]
    exact (hMA Finset.univ).const_mul _
  have hXmeas : Measurable (fun x ↦ ZX (trace x)) := by
    simp_rw [← hX]
    exact (hMB Finset.univ).const_mul _
  have hPM := measurable_torusPrefixEstimate_of project hMB r
  have hTM := measurable_torusPrefixEstimate_of trace hMA r
  have hGood : MeasurableSet Good := by
    change MeasurableSet {x | |(Run (trace x)).1.1 - ZX (trace x)| ≤ ε * ZX (trace x) ∧
      |(Run (trace x)).1.2 - ZX (trace x) / Z (trace x)| ≤ ε * (ZX (trace x) / Z (trace x))}
    simp_rw [hvalue]
    exact (measurableSet_le (continuous_abs.measurable.comp (hPM.sub hXmeas))
      (hXmeas.const_mul ε)).inter (measurableSet_le
      (continuous_abs.measurable.comp ((hPM.div hTM).sub (hXmeas.div hZmeas)))
      ((hXmeas.div hZmeas).const_mul ε))
  have hbad : μ.real Goodᶜ ≤ η := by
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae
      (μ := μ) (s := Goodᶜ) (t := B₁ ∪ B₂) ?_)).trans ?_
    · filter_upwards [hA, hB] with x hxA hxB
      intro hnot
      by_contra hout
      have hnum : |torusPrefixEstimate (project x) r - torusFullWeight (project x)| ≤
          δ * torusFullWeight (project x) :=
        le_of_not_gt (fun h ↦ hout (Or.inl h))
      have hden : |torusPrefixEstimate (trace x) r - torusFullWeight (trace x)| ≤
          δ * torusFullWeight (trace x) :=
        le_of_not_gt (fun h ↦ hout (Or.inr h))
      have hscale : 0 < torusWeightScale L D p := by unfold torusWeightScale; positivity
      have hzp : 0 < torusFullWeight (trace x) := mul_pos hscale (hxA _)
      have hxp : 0 < torusFullWeight (project x) := mul_pos hscale (hxB _)
      apply hnot
      change |(Run (trace x)).1.1 - ZX (trace x)| ≤ ε * ZX (trace x) ∧
        |(Run (trace x)).1.2 - ZX (trace x) / Z (trace x)| ≤ ε * (ZX (trace x) / Z (trace x))
      rw [hvalue, ← hX, ← hZ]
      exact ⟨hnum.trans (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hxp.le),
        denseBath_ratio_relative hxp hzp hε hε₁.le hnum hden⟩
    · calc
        _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le _ _
        _ ≤ η := by dsimp [q] at h₁ h₂; linarith
  refine ⟨hGood, ?_, prefixRadius_le_log_bound (Nat.mul_pos hN hN) hC hβ hδ hδ₁ hq hq₁, ?_⟩
  · have hOne : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [measureReal_compl hGood, hOne] at hbad
    linarith
  · intro A
    have hm : c.removed.card ≤ N := by simpa [N, TorusVertex] using Finset.card_le_univ c.removed
    have hd : 1 ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have hcount := denseBathNormApproxCount_le (p := p) hLp hD (r := r) hm
    have hbound := prefix_radius_power_le (Nat.mul_pos hN hN) hC hβ hδ hδ₁ hq hq₁ hd 32 32
    have hpower : (D : ℝ) ^ (32 * r + 32) ≤
        ((D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
          (((N * N : ℕ) : ℝ) / (δ * q)) ^ a := by
      norm_num [r, a] at hbound ⊢
      exact hbound
    rw [show Run A = _ from run_denseBathNormApproxArithmetic c A φ hD'.ne'
      (prefixRadius_pos (N * N) C β δ q)]
    calc
      _ ≤ (15 * p + 55) * N * (D : ℝ) ^ (32 * r + 32) := by exact_mod_cast hcount
      _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = _ := by ring

/-- Normalize each active projected site's Gram by its mean, as in the
dense-bath cross-ratio analysis. -/
def denseBathMeanNormalizedWeight (c : Cut (torusGraph L L)) (A : SquareTorusRows L D p)
    (φ : c.removed → Fin p → ℂ) (U : Finset (BathSites L)) : ℝ :=
  partialContraction (c.projectedSiteRows A φ) U /
    ∏ x ∈ U, c.projectedGaussianSiteScale p x

omit [Fact (2 < L)] in
/-- The sitewise mean scales cancel in the two-hole cross-ratio, so decay
for the manuscript's normalized network is directly usable by the estimator. -/
theorem denseBathMeanNormalizedCrossRatio_eq (c : Cut (torusGraph L L))
    (A : SquareTorusRows L D p) (φ : c.removed → Fin p → ℂ)
    (U : Finset (BathSites L)) (v w : BathSites L) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    let F := denseBathMeanNormalizedWeight c A φ
    F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U)) =
      denseBathCrossRatio (c.projectedSiteRows A φ) U v w := by
  classical
  let F := partialContraction (c.projectedSiteRows A φ)
  let a (x : BathSites L) := c.projectedGaussianSiteScale p x
  have ha (x : BathSites L) : a x ≠ 0 := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    dsimp [a, Cut.projectedGaussianSiteScale]
    split
    · exact inv_ne_zero hp
    · exact one_ne_zero
  let M := ∏ x ∈ U, a x
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ ↦ ha x)
  have hvi : v ∉ insert w U := by simp [hvw, hv]
  unfold denseBathMeanNormalizedWeight denseBathCrossRatio
  simp only [Finset.prod_insert hvi, Finset.prod_insert hv, Finset.prod_insert hw]
  change (F (insert v (insert w U)) / (a v * (a w * M))) * (F U / M) /
    ((F (insert v U) / (a v * M)) * (F (insert w U) / (a w * M))) = _
  rw [div_mul_div_comm, div_mul_div_comm]
  have hscale : a v * (a w * M) * M = (a v * M) * (a w * M) := by ring
  rw [hscale]
  simp only [div_eq_mul_inv]
  exact mul_div_mul_right _ _ (inv_ne_zero (mul_ne_zero (mul_ne_zero (ha v) hM) (mul_ne_zero (ha w) hM)))

omit [Fact (2 < L)] in
/-- Use a decay proof for mean-normalized projected site operators directly in
the counted estimator. -/
theorem denseBathFixedProfileDecay_of_meanNormalized (c : Cut (torusGraph L L))
    (φ : c.removed → Fin p → ℂ) {C β : ℝ}
    (hDecay : ∀ U : Finset (BathSites L), ∀ v w : BathSites L, v ≠ w → v ∉ U → w ∉ U →
      let μ := gaussianGraphLaw (torusGraph L L) D p
      let F (x : BathSamples L D p) := denseBathMeanNormalizedWeight c (gaussianGraphRows x) φ
      let M (x : BathSamples L D p) := |Real.log
        (F x (insert v (insert w U)) * F x U / (F x (insert v U) * F x (insert w U)))|
      Integrable M μ ∧ (∫ z, M z ∂μ) ≤ C * Real.exp (-β * (torusGraph L L).dist v w)) :
    DenseBathFixedProfileDecay (c.projectedGaussianRows (D := D) φ) C β := by
  intro U v w hvw hv hw
  have h := hDecay U v w hvw hv hw
  dsimp only at h
  simp_rw [denseBathMeanNormalizedCrossRatio_eq c _ φ U v w hvw hv hw] at h
  exact h

end PEPSProofs.ReadoutBorn
