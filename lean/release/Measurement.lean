import PEPSProofs.BornSparseSampling
import PEPSProofs.CircuitDensePair
import PEPSProofs.CircuitRotatedSamplers
import PEPSProofs.DenseBathSamplingTheorem

/-! Execution-level statements for the sparse and traced-box measurement
theorems. Total variation is evaluated on the mass of the actual return
value under independent uniform inputs. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass transcript)
open Circuit (SamplingEval PairEval rows)

variable {L D p : ℕ} [NeZero L] [NeZero p] [Fact (1 < L)] [Fact (2 < L)]

theorem sparse_with_circuit {k : ℕ} (hk : 0 < k) (e : Fin k ↪ TorusVertex L L)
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
    let ℓ := sharpSparseSamplingRadius L p k C θ ε η
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let ν := Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval)
    let E (A : SquareTorusRows L D p) := countedSharpSparseTranscript A e ℓ
    SamplingEval (m := k) (p := p) rows id E ∧
      μ.real {z | ε < finiteTV (sharpOrderedHistoryMass (gaussianGraphRows z) e)
        (fun h ↦ ν.real {u | (E (gaussianGraphRows z) u).run.1 = h})} ≤ η ∧
      (ℓ : ℝ) ≤ 1 + 4 / β * Real.log (C₁ * X) ∧
      ∀ A u, ((E A u).run.2.toAdd : ℝ) ≤
        (6 * (p : ℝ) + 26) * C₁ ^ a * ((k * p * (L * L) : ℕ) : ℝ) * X ^ (2 * a) := by
  intro C θ β a C₁ X ℓ μ ν E
  obtain ⟨_, _, hRadius, hLaw, hCost⟩ :=
    bornSparseSampling hk e hD hp hr hSep hs hs₁ ht hε hε₁ hη hη₁ hc hc' hc₁ hPerc
  refine ⟨Circuit.sparseSampler hD.ne' e ℓ, ?_, hRadius, hCost⟩
  let P := fun z : gaussianGraphSamples (torusGraph L L) D p ↦
    sharpOrderedHistoryMass (gaussianGraphRows z) e
  let Q := fun z : gaussianGraphSamples (torusGraph L L) D p ↦
    transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e ℓ i h)) k
  have hFail : μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η :=
    bornSparseSampling_probability e hD hp hr hSep hs hs₁ ht hε hη hc hc' hc₁ hPerc
  have hAll : ∀ᵐ z ∂μ, ∀ H y U,
      0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    exact ae_all_iff.mpr fun H ↦ ae_all_iff.mpr fun y ↦
      gaussianGraph_bornDefect_ae_pos hD.ne' (NeZero.ne p) H y
  apply le_trans _ hFail
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hAll, hLaw] with z hz hl
  have heq : (fun h ↦ ν.real {u | (E (gaussianGraphRows z) u).run.1 = h}) = Q z := by
    funext h
    have hw (n : ℕ) (g : Fin n → Fin p) (b : Fin p) :
        0 < sharpSparseOrderedWeight (gaussianGraphRows z) e ℓ n g b := by
      unfold sharpSparseOrderedWeight
      split
      · exact bornSharpSparseOrderedEstimate_pos _ _ _ _ (hz _ _)
      · exact zero_lt_one
    have hQ : 0 ≤ Q z h := SequentialSampling.transcript_nonneg _
      (fun i g b ↦ (SequentialSampling.normalizedMass_pos _ (hw i g) b).le) k h
    exact (congrArg ENNReal.toReal (hl h)).trans (ENNReal.toReal_ofReal hQ)
  change ε < finiteTV (P z) (fun h ↦ ν.real {u | (E (gaussianGraphRows z) u).run.1 = h}) →
    ε < finiteTV (P z) (Q z)
  rw [heq]
  exact id

/-- Both estimates use one circuit with one counter and a single good set.
The constants precede every size, profile and local unit vector. -/
theorem dense_pair_with_circuit {k : ℕ} (hp : 1 < p) (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)]
          (X Y : Finset (TorusVertex n n)),
        DenseBathTracedBoxCover k X → Y ⊆ X →
        ∀ φ : Y → Fin p → ℂ, (∀ v, ∑ s, Complex.normSq (φ v s) = 1) →
          let c := denseBathMeasurementCut Y
          DenseBathFixedProfileDecay (c.projectedGaussianRows (D := D) φ) C β ∧
          ∀ {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
            let N := n * n
            let δ := ε / 4
            let q := η / 2
            let a := 64 * Real.log D / β
            let μ := gaussianGraphLaw (torusGraph n n) D p
            let E (A : SquareTorusRows n D p) :=
              denseBathNormApproxArithmetic c A φ (prefixRadius_pos (N * N) C β δ q)
            let Z (A : SquareTorusRows n D p) := graphSquaredNorm A
            let ZY (A : SquareTorusRows n D p) := projectedStateNorm (c.cutWavefunction A) φ
            let Good := {x : gaussianGraphSamples (torusGraph n n) D p |
              let A := gaussianGraphRows x
              |(E A).run.1.1 - ZY A| ≤ ε * ZY A ∧
              |(E A).run.1.2 - ZY A / Z A| ≤ ε * (ZY A / Z A)}
            PairEval rows E ∧ MeasurableSet Good ∧ 1 - η ≤ μ.real Good ∧
              ∀ A, ((E A).run.2.toAdd : ℝ) ≤
                ((15 * p + 55) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
                  N * (((N * N : ℕ) : ℝ) / (δ * q)) ^ a := by
  obtain ⟨C, β, hC, hβ, h⟩ := denseBath_fixedProfile_theorem hp hk hD
  have hD' : D ≠ 0 := by have := (le_max_left 64 (11 * k)).trans hD; omega
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ X Y hX hY φ hφ c
  obtain ⟨hdecay, hpair⟩ := h n X Y hX hY φ hφ
  refine ⟨hdecay, ?_⟩
  intro ε η hε hε' hη hη'
  obtain ⟨hm, hprob, _, hcost⟩ := hpair hε hε' hη hη'
  exact ⟨Circuit.densePair hD' c φ (prefixRadius_pos _ _ _ _ _), hm, hprob, hcost⟩

/-- One sample includes the basis rotation, then a paid scan for every
measured site. The pushforward is for the returned value of this run. -/
theorem dense_sampler_with_circuit {k : ℕ} (hp : 1 < p) (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] {m : ℕ}
          (e : Fin m ↪ TorusVertex n n) (X : Finset (TorusVertex n n)),
        DenseBathTracedBoxCover k X → reportedSites e ⊆ X →
        ∀ (b : TorusVertex n n → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
          {ε η : ℝ}, 0 < ε → ε < 1 → 0 < η → η < 1 →
          let r := sharpSparseSamplingRadius n p m C (Real.exp (-β)) ε η
          let hr : 0 < r := prefixRadius_pos _ _ _ _ _
          let W (v : TorusVertex n n) := denseBathBasisUnitary (b v)
          let μ := gaussianGraphLaw (torusGraph n n) D p
          let ν := Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)
          let E (A : SquareTorusRows n D p) := countedDenseBathTranscriptInBasis W A e hr
          let N := n * n
          let a := 64 * Real.log D / β
          SamplingEval (p := p) (m := m) rows id E ∧
            μ.real {z | ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
              (fun h ↦ ν.real {u | (E (gaussianGraphRows z) u).run.1 = h})} ≤ η ∧
            m ≤ N ∧
            ∀ A u, ((E A u).run.2.toAdd : ℝ) ≤
              ((2 * N * p ^ 2 * D ^ 4 : ℕ) : ℝ) +
                (m : ℝ) * p * ((6 * p + 27) * N * ((D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
                  (((m * p * N ^ 2 : ℕ) : ℝ) / (ε * η)) ^ a + 4) := by
  obtain ⟨C, β, hC, hβ, h⟩ := denseBath_countedSampler hp hk hD
  have hD' : D ≠ 0 := by have := (le_max_left 64 (11 * k)).trans hD; omega
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ m e X hX hY b ε η hε hε' hη hη' r hr W
  exact ⟨Circuit.denseBasisSampler hD' e W hr, h n e X hX hY b hε hε' hη hη'⟩

end PEPSProofs.ReadoutBorn

#print axioms PEPSProofs.ReadoutBorn.sparse_with_circuit
#print axioms PEPSProofs.ReadoutBorn.dense_pair_with_circuit
#print axioms PEPSProofs.ReadoutBorn.dense_sampler_with_circuit
