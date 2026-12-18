import PEPSProofs.CircuitNative

/-! The labelled square-torus version of `thm:A`, including periods 1 and 2. -/

namespace PEPSProofs

open MeasureTheory TorusArithmetic
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

variable {L D p : ℕ} [NeZero L]

/-- At periods 1 and 2 the estimator always takes the exact branch. -/
def NativeActualPrefixLocality (L D p : ℕ) [NeZero L] (C β : ℝ) : Prop :=
  ∀ h : 2 < L, let _ : Fact (1 < L) := ⟨by omega⟩; TorusActualPrefixLocality L D p C β

/-- Uniform arithmetic bound for the exact fallback below period three. -/
def nativeSmallCost (D p : ℕ) : ℕ :=
  4 * D ^ 8 * (3 * p) + 10 * ((D * D) ^ 2) ^ 3 + (D * D) ^ 2

theorem run_nativePrefixArithmetic_small (A : NativeTorusRows L D p) {r : ℕ} (hr : 0 < r)
    (hL : L ≤ 2) :
    (nativePrefixArithmetic A hr).run.1 = nativeTorusSquaredNorm A ∧
      (nativePrefixArithmetic A hr).run.2.toAdd ≤ nativeSmallCost D p := by
  have h := run_nativeTorusNorm_small A hL
  have hL' : ¬ 2 < L := by omega
  simp only [nativePrefixArithmetic, dite_eq_right hL',
    TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    TNLean.MPS.AreaLaw.RationalContractionCost.run_pure]
  exact ⟨by simpa only [Complex.ofReal_re] using congrArg Complex.re h.1,
    by simpa [nativeSmallCost] using h.2⟩

private theorem nativePrefixArithmetic_regular (hL : 2 < L) (hD : D ≠ 0) (hp : p ≠ 0)
    {r : ℕ} (hr : 0 < r) (x : nativeTorusSamples L D p) :
    let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨hL⟩
    let y := nativeSamplesToGraph x
    (nativePrefixArithmetic (nativeTorusGaussianRows x) hr).run.1 =
      torusPrefixEstimate (gaussianGraphRows y) r ∧
    nativeTorusSquaredNorm (nativeTorusGaussianRows x) = torusFullWeight (gaussianGraphRows y) := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  let _ : Fact (2 < L) := ⟨hL⟩
  dsimp only
  rw [gaussianGraphRows_nativeSamplesToGraph, nativePrefixArithmetic, dite_eq_left hL,
    run_torusPrefixArithmetic _ hD hr, torusFullWeight_eq_graphSquaredNorm _ hp hD,
    graphSquaredNorm_nativeRowsToSquare]
  exact ⟨rfl, rfl⟩

theorem nativePrefixArithmetic_probability (hD : 2 ≤ D) (hp : 2 ≤ p)
    {C β ε η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η)
    (hlocality : NativeActualPrefixLocality L D p C β) :
    let K := ((p : ℝ) / (p - 1)) * C
    let estimate := fun A : NativeTorusRows L D p ↦
      (nativePrefixArithmetic A (prefixRadius_pos (L * L) K β ε η)).run.1
    (nativeTorusLaw L D p).real {x |
      |estimate (nativeTorusGaussianRows x) - nativeTorusSquaredNorm (nativeTorusGaussianRows x)| >
        ε * nativeTorusSquaredNorm (nativeTorusGaussianRows x)} ≤ η := by
  let K := ((p : ℝ) / (p - 1)) * C
  let r := prefixRadius (L * L) K β ε η
  have hr : 0 < r := prefixRadius_pos (L * L) K β ε η
  let bad : Set (nativeTorusSamples L D p) := {x |
    |(nativePrefixArithmetic (nativeTorusGaussianRows x) hr).run.1 -
      nativeTorusSquaredNorm (nativeTorusGaussianRows x)| > ε * nativeTorusSquaredNorm (nativeTorusGaussianRows x)}
  change (nativeTorusLaw L D p).real bad ≤ η
  by_cases hL : 2 < L
  · let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨hL⟩
    let B : Set (gaussianGraphSamples (torusGraph L L) D p) := {x |
      |torusPrefixEstimate (gaussianGraphRows x) r - torusFullWeight (gaussianGraphRows x)| >
        ε * torusFullWeight (gaussianGraphRows x)}
    have hset : bad = nativeSamplesToGraph ⁻¹' B := by
      ext x
      have h := nativePrefixArithmetic_regular hL (by omega : D ≠ 0) (by omega : p ≠ 0) hr x
      simp only [bad, B, Set.mem_ofPred_eq, Set.mem_preimage, h.1, h.2]
    rw [hset, nativeSamplesToGraph_real_preimage]
    exact torus_gaussian_prefix_accuracy (by omega) (by omega) hC hβ hε hη (hlocality hL)
  · have hset : bad = ∅ := by
      ext x
      have hn : 0 ≤ nativeTorusSquaredNorm (nativeTorusGaussianRows x) :=
        Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)
      simp [bad, (run_nativePrefixArithmetic_small (nativeTorusGaussianRows x) hr (by omega)).1,
        not_lt.mpr (mul_nonneg hε.le hn)]
    rw [hset, measureReal_empty]
    exact hη.le

noncomputable def nativePrefixPrefactor (D p : ℕ) (K β : ℝ) : ℝ :=
  (6 * p + 27) * (D : ℝ) ^ 64 * prefixRadiusFactor K β ^ (64 * Real.log D / β) + nativeSmallCost D p

theorem nativePrefixArithmetic_cost (A : NativeTorusRows L D p) (hD : 2 ≤ D)
    {K β ε η : ℝ} (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    let N := L * L
    let exponent := 64 * Real.log D / β
    ((nativePrefixArithmetic A (prefixRadius_pos N K β ε η)).run.2.toAdd : ℝ) ≤
      nativePrefixPrefactor D p K β * N * ((N : ℝ) / (ε * η)) ^ exponent := by
  let N := L * L
  let exponent := 64 * Real.log D / β
  let F := (6 * (p : ℝ) + 27) * (D : ℝ) ^ 64 * prefixRadiusFactor K β ^ exponent
  let r := prefixRadius N K β ε η
  have hr : 0 < r := prefixRadius_pos N K β ε η
  let x := (N : ℝ) / (ε * η)
  change ((nativePrefixArithmetic A hr).run.2.toAdd : ℝ) ≤ (F + nativeSmallCost D p) * N * x ^ exponent
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hx : 1 ≤ x := by
    apply (le_div_iff₀ (mul_pos hε hη)).2
    rw [one_mul]
    exact (mul_le_mul hε1 hη1 hη.le zero_le_one).trans (by simpa using hN)
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hxe : 1 ≤ x ^ exponent := Real.one_le_rpow hx (by
    dsimp only [exponent]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hD')) hβ.le)
  have hfactor : 0 ≤ prefixRadiusFactor K β := zero_le_one.trans (le_max_left _ _)
  have hpref : 0 ≤ F := by dsimp only [F]; positivity
  by_cases hL : 2 < L
  · let _ : Fact (1 < L) := ⟨by omega⟩
    let _ : Fact (2 < L) := ⟨hL⟩
    simp only [nativePrefixArithmetic, dite_eq_left hL,
      run_torusPrefixArithmetic _ (by omega : D ≠ 0) hr]
    have hcost := torusEstimateCount_polynomial (p := p) (NeZero.pos L) hD hK hβ hε hε1 hη hη1
    exact hcost.trans (by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have hsmall : ((nativePrefixArithmetic A hr).run.2.toAdd : ℝ) ≤ nativeSmallCost D p := by
      exact_mod_cast (run_nativePrefixArithmetic_small A hr (by omega)).2
    calc
      _ ≤ (nativeSmallCost D p : ℝ) := hsmall
      _ = (nativeSmallCost D p : ℝ) * 1 * 1 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hpref

/-- `thm:A` for the original labelled torus. The count is of scalar arithmetic
on the supplied tensors at the radius fixed by the problem parameters. -/
theorem thmA (hD : 2 ≤ D) (hp : 2 ≤ p) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (hlocality : NativeActualPrefixLocality L D p C β) :
    let N := L * L
    let K := ((p : ℝ) / (p - 1)) * C
    let exponent := 64 * Real.log D / β
    let evaluate := fun A : NativeTorusRows L D p ↦ nativePrefixArithmetic A (prefixRadius_pos N K β ε η)
    Circuit.RealEval Circuit.nativeRows evaluate ∧
    (∀ A, ((evaluate A).run.2.toAdd : ℝ) ≤ nativePrefixPrefactor D p K β * N * ((N : ℝ) / (ε * η)) ^ exponent) ∧
    (nativeTorusLaw L D p).real {x |
      |(evaluate (nativeTorusGaussianRows x)).run.1 - nativeTorusSquaredNorm (nativeTorusGaussianRows x)| >
        ε * nativeTorusSquaredNorm (nativeTorusGaussianRows x)} ≤ η := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hK : 0 < (p : ℝ) / (p - 1) * C := by positivity
  exact ⟨Circuit.nativePrefix (by omega : D ≠ 0) (prefixRadius_pos (L * L) _ β ε η),
    fun A ↦ nativePrefixArithmetic_cost A hD hK hβ hε hε1.le hη hη1.le,
    nativePrefixArithmetic_probability hD hp hC hβ hε hη hlocality⟩

end PEPSProofs
