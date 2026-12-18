import PEPSProofs.DenseBathDecay
import PEPSProofs.DenseBathBasis

/-! The original-Gaussian fixed-profile conclusions of the dense-bath theorem. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {L D p k : ℕ}

/-- A traced site occurs in every translated square of the periodically
extended lattice, including translates of squares larger than the period. -/
def DenseBathTracedBoxCover (k : ℕ) (X : Finset (TorusVertex L L)) : Prop :=
  ∀ origin : TorusVertex L L, ∃ i j : Fin k,
    (origin.1 + (i.val : ZMod L), origin.2 + (j.val : ZMod L)) ∉ X

theorem DenseBathTracedBoxCover.of_subset {X Y : Finset (TorusVertex L L)}
    (hX : DenseBathTracedBoxCover k X) (hY : Y ⊆ X) : DenseBathTracedBoxCover k Y := by
  intro origin
  obtain ⟨i, j, hij⟩ := hX origin
  exact ⟨i, j, fun h ↦ hij (hY h)⟩

private theorem denseBath_uniform_fixedProfile_decay [NeZero p]
    (hp : 1 < p) (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (X : Finset (TorusVertex L L)),
        DenseBathTracedBoxCover k X →
        DenseBathFixedProfileDecay (gaussianGraphRows (G := torusGraph L L) (D := D) (p := p)) C β ∧
        ∀ Y : Finset (TorusVertex L L), Y ⊆ X →
          ∀ φ : Y → Fin p → ℂ, (∀ v, ∑ s, Complex.normSq (φ v s) = 1) →
            DenseBathFixedProfileDecay ((denseBathMeasurementCut Y).projectedGaussianRows (D := D) φ) C β := by
  obtain ⟨C, β, hC, hβ, hDecay⟩ := denseBath_bornDefectCrossRatio_log_decay hp hk hD
  have hD₀ : D ≠ 0 := by have := (le_max_left 64 (11 * k)).trans hD; omega
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ X hX
  let y₀ : (∅ : Finset (TorusVertex L L)) → Fin p := fun _ ↦ 0
  have hOriginal :=
    gaussianGraphBornTilt_empty_eq (G := torusGraph L L) (D := D) hD₀ hp y₀
  have hSharp (Y : Finset (TorusVertex L L)) (hY : DenseBathTracedBoxCover k Y) :
      DenseBathFixedProfileDecay
        (fun z : gaussianGraphSamples (torusGraph L L) D p ↦
          bornDefectRows (gaussianGraphRows z) Y (fun _ ↦ 0)) C β := by
    intro U v w hvw hv hw
    have h := hDecay L ∅ Y y₀ (fun _ ↦ 0) hY U v w hvw hv hw
    dsimp only at h
    rw [hOriginal] at h
    exact h
  have hEmpty (A : SquareTorusRows L D p) :
      bornDefectRows A (∅ : Finset (TorusVertex L L)) (fun _ ↦ 0) = A := by
    funext v s i
    simp [bornDefectRows]
  refine ⟨?_, ?_⟩
  · simpa only [hEmpty] using hSharp ∅ (hX.of_subset (Finset.empty_subset X))
  · intro Y hY φ hφ
    exact denseBathFixedProfileDecay_of_sharpZero (denseBathMeasurementCut Y) φ hφ
      (hSharp Y (hX.of_subset hY))

/-- Dense-bath clause (i) on the original Gaussian law, for the paper's
mean-normalized cross-ratio and any fixed unit-vector subprofile. -/
theorem denseBath_fixedProfile_log_decay [NeZero p]
    (hp : 1 < p) (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (X Y : Finset (TorusVertex L L)),
        DenseBathTracedBoxCover k X → Y ⊆ X →
        ∀ φ : Y → Fin p → ℂ, (∀ v, ∑ s, Complex.normSq (φ v s) = 1) →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let c := denseBathMeasurementCut Y
          let μ := gaussianGraphLaw (torusGraph L L) D p
          let F (z : gaussianGraphSamples (torusGraph L L) D p) :=
            denseBathMeanNormalizedWeight c (gaussianGraphRows z) φ
          let Q (z : gaussianGraphSamples (torusGraph L L) D p) :=
            F z (insert v (insert w U)) * F z U / (F z (insert v U) * F z (insert w U))
          Integrable (fun z ↦ |Real.log (Q z)|) μ ∧
            (∫ z, |Real.log (Q z)| ∂μ) ≤ C * Real.exp (-β * ((torusGraph L L).dist v w : ℝ)) := by
  obtain ⟨C, β, hC, hβ, hProfiles⟩ := denseBath_uniform_fixedProfile_decay hp hk hD
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ X Y hX hY φ hφ U v w hvw hv hw c μ F Q
  have h := (hProfiles L X hX).2 Y hY φ hφ U v w hvw hv hw
  have hQ (z : gaussianGraphSamples (torusGraph L L) D p) :
      Q z = denseBathCrossRatio (c.projectedGaussianRows φ z) U v w :=
    denseBathMeanNormalizedCrossRatio_eq c (gaussianGraphRows z) φ U v w hvw hv hw
  simpa only [hQ] using h

/-- Dense-bath clauses (i) and (ii) with shared constants. The algorithm
uses the original arrays and simultaneously estimates the prescribed
product-projector weight and its Born probability. -/
theorem denseBath_fixedProfile_theorem [NeZero p]
    (hp : 1 < p) (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (X Y : Finset (TorusVertex L L)),
        DenseBathTracedBoxCover k X → Y ⊆ X →
        ∀ φ : Y → Fin p → ℂ, (∀ v, ∑ s, Complex.normSq (φ v s) = 1) →
          let c := denseBathMeasurementCut Y
          DenseBathFixedProfileDecay (c.projectedGaussianRows (D := D) φ) C β ∧
          ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
            let N := L * L
            let δ := ε / 4
            let q := η / 2
            let r := prefixRadius (N * N) C β δ q
            let a := 64 * Real.log D / β
            let μ := gaussianGraphLaw (torusGraph L L) D p
            let Run (A : SquareTorusRows L D p) :=
              (denseBathNormApproxArithmetic c A φ (prefixRadius_pos (N * N) C β δ q)).run
            let Z (A : SquareTorusRows L D p) := graphSquaredNorm A
            let ZY (A : SquareTorusRows L D p) := projectedStateNorm (c.cutWavefunction A) φ
            let Good := {x : gaussianGraphSamples (torusGraph L L) D p |
              let A := gaussianGraphRows x
              |(Run A).1.1 - ZY A| ≤ ε * ZY A ∧
              |(Run A).1.2 - ZY A / Z A| ≤ ε * (ZY A / Z A)}
            MeasurableSet Good ∧ 1 - η ≤ μ.real Good ∧
              (r : ℝ) ≤ 1 + 2 / β * Real.log (prefixRadiusFactor C β * (N * N : ℕ) / (δ * q)) ∧
              ∀ A, ((Run A).2.toAdd : ℝ) ≤
                ((15 * p + 55) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
                  N * (((N * N : ℕ) : ℝ) / (δ * q)) ^ a := by
  obtain ⟨C, β, hC, hβ, hProfiles⟩ := denseBath_uniform_fixedProfile_decay hp hk hD
  have hD₂ : 2 ≤ D := by have := (le_max_left 64 (11 * k)).trans hD; omega
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ X Y hX hY φ hφ c
  obtain ⟨hTrace, hProjected⟩ := hProfiles L X hX
  have hLocal := hProjected Y hY φ hφ
  refine ⟨hLocal, ?_⟩
  intro ε η hε hε₁ hη hη₁
  exact denseBathNormApproximation Y φ hφ hD₂ hp hC hβ hε hε₁ hη hη₁ hTrace hLocal

end PEPSProofs.ReadoutBorn
