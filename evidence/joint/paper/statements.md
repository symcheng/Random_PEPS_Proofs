# Main-text statements in Lean

## `thm:A`

### `PEPSProofs.thmA`

```lean
∀ {L D p : ℕ} [inst : NeZero L],
  2 ≤ D →
    2 ≤ p →
      ∀ {C β ε η : ℝ},
        0 < C →
          0 < β →
            0 < ε →
              ε < 1 →
                0 < η →
                  η < 1 →
                    PEPSProofs.NativeActualPrefixLocality L D p C β →
                      have N := L * L;
                      have K := ↑p / (↑p - 1) * C;
                      have exponent := 64 * Real.log ↑D / β;
                      have evaluate := fun A => PEPSProofs.nativePrefixArithmetic A ⋯;
                      PEPSProofs.Circuit.RealEval PEPSProofs.Circuit.nativeRows evaluate ∧
                        (∀ (A : PEPSProofs.NativeTorusRows L D p),
                            ↑(Multiplicative.toAdd (WriterT.run (evaluate A)).2) ≤
                              PEPSProofs.nativePrefixPrefactor D p K β * ↑N * (↑N / (ε * η)) ^ exponent) ∧
                          (PEPSProofs.nativeTorusLaw L D p).real
                              {x |
                                |(WriterT.run (evaluate (PEPSProofs.nativeTorusGaussianRows x))).1 -
                                      PEPSProofs.nativeTorusSquaredNorm (PEPSProofs.nativeTorusGaussianRows x)| >
                                  ε * PEPSProofs.nativeTorusSquaredNorm (PEPSProofs.nativeTorusGaussianRows x)} ≤
                            η
```

### `PEPSProofs.thmA_regular_torus`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)],
  2 ≤ D →
    2 ≤ p →
      ∀ {C β ε η : ℝ},
        0 < C →
          0 < β →
            0 < ε →
              ε < 1 →
                0 < η →
                  η < 1 →
                    PEPSProofs.TorusActualPrefixLocality L D p C β →
                      have N := L * L;
                      have K := ↑p / (↑p - 1) * C;
                      have exponent := 64 * Real.log ↑D / β;
                      ∃ evaluate,
                        PEPSProofs.Circuit.NormEval evaluate ∧
                          (∀ (A : PEPSProofs.SquareTorusRows L D p),
                              ↑(Multiplicative.toAdd (WriterT.run (evaluate A)).2) ≤
                                (6 * ↑p + 27) * ↑D ^ 64 * PEPSProofs.prefixRadiusFactor K β ^ exponent * ↑N *
                                  (↑N / (ε * η)) ^ exponent) ∧
                            (PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p).real
                                {x |
                                  |(WriterT.run (evaluate (PEPSProofs.gaussianGraphRows x))).1 -
                                        PEPSProofs.graphSquaredNorm (PEPSProofs.gaussianGraphRows x)| >
                                    ε * PEPSProofs.graphSquaredNorm (PEPSProofs.gaussianGraphRows x)} ≤
                              η
```

### `PEPSProofs.Circuit.nativePrefix`

```lean
∀ {L D p : ℕ} [inst : NeZero L],
  D ≠ 0 →
    ∀ {r : ℕ} (hr : 0 < r),
      PEPSProofs.Circuit.RealEval PEPSProofs.Circuit.nativeRows fun A => PEPSProofs.nativePrefixArithmetic A hr
```

### `PEPSProofs.Circuit.reject_zero_norm`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)],
  D ≠ 0 →
    p ≠ 0 →
      ¬PEPSProofs.Circuit.RealEval PEPSProofs.Circuit.rows fun T =>
          WriterT.mk (PEPSProofs.graphSquaredNorm T, Multiplicative.ofAdd 0)
```

## `fd:thm:toruscontours`

### `PEPSProofs.FrontierFive.torusContours`

```lean
(∀ (D : ℕ), 5 ≤ D → PEPSProofs.FrontierFive.TorusContourRelativeNorm D) ∧
  (∀ (ρ : ℝ),
      991 / 1000 < ρ →
        ρ < 1 → ∃ C, 0 < C ∧ ∀ (D : ℕ), 5 ≤ D → D ≤ 12 → PEPSProofs.FrontierFive.TorusContourResponse D C ρ) ∧
    ∀ (ρ : ℝ),
      917 / 1000 < ρ → ρ < 1 → ∃ C, 0 < C ∧ ∀ (D : ℕ), 13 ≤ D → PEPSProofs.FrontierFive.TorusContourResponse D C ρ
```

## `fd:thm:fivefull`

### `PEPSProofs.fiveFullTorus`

```lean
∀ (L p : ℕ) (hL : 3 ≤ L) (hp : 2 ≤ p), PEPSProofs.FiveFullTorusGuarantees L p
```

## `fd:thm:fullfrontier`

### `PEPSProofs.FrontierFive.fullFrontier`

```lean
∀ (D p : ℕ),
  PEPSProofs.FrontierFive.FullFrontierDimensions p D →
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ (L : ℕ) (hL : 3 ≤ L), PEPSProofs.FrontierFive.FullFrontierGuarantees L D p C c
```

## `ext:thm:fullobservables`

### `PEPSProofs.FrontierFive.fullObservables`

```lean
∀ {L D p : ℕ} (hL : 3 ≤ L),
  PEPSProofs.FrontierFive.FullObservablesDimensions p D →
    ∀ {m : ℕ},
      1 ≤ m →
        ∀ (X : Finset (TNLean.PEPS.TorusVertex L L)),
          X.card ≤ m →
            ∀ (φ : ↥X → Fin p → ℂ),
              (∀ (v : ↥X), ∑ s, Complex.normSq (φ v s) = 1) →
                ∀ (O : Matrix (↥X → Fin p) (↥X → Fin p) ℂ),
                  O.IsHermitian →
                    ∀ (i j : TNLean.PEPS.TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ),
                      A.IsHermitian →
                        B.IsHermitian →
                          ‖A‖ ≤ 1 →
                            ‖B‖ ≤ 1 →
                              ∀ {ε η : ℝ},
                                0 < ε →
                                  ε < 1 →
                                    0 < η →
                                      η < 1 →
                                        have ψ := fun X_1 x =>
                                          (PEPSProofs.FrontierFive.exteriorCut (TNLean.PEPS.torusGraph L L)
                                                X_1).cutWavefunction
                                            (PEPSProofs.gaussianGraphRows x);
                                        have μ := PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p;
                                        have n := fun x => PEPSProofs.projectedStateNorm (ψ X x) φ;
                                        have q := fun x => n x / PEPSProofs.observableStateNorm (ψ X x);
                                        have e := fun x => (PEPSProofs.normalizedObservableExpectation (ψ X x)) O;
                                        have corr := fun x =>
                                          (PEPSProofs.normalizedObservableExpectation (ψ {i, j} x))
                                              (PEPSProofs.FrontierFive.pairProductObservable i j hij A B) -
                                            (PEPSProofs.normalizedObservableExpectation (ψ {i} x))
                                                (PEPSProofs.FrontierFive.singletonObservable i A) *
                                              (PEPSProofs.normalizedObservableExpectation (ψ {j} x))
                                                (PEPSProofs.FrontierFive.singletonObservable j B);
                                        ∃ evaluate,
                                          PEPSProofs.Circuit.ObservablesEval PEPSProofs.Circuit.rows evaluate ∧
                                            (∀ (T : PEPSProofs.SquareTorusRows L D p),
                                                ↑(Multiplicative.toAdd (WriterT.run (evaluate T)).2) ≤
                                                  PEPSProofs.FrontierFive.uniformObservablesCostBound (L * L) D p m
                                                    (PEPSProofs.FrontierFive.fullExteriorConstant D (max m 2))
                                                    (PEPSProofs.FrontierFive.fullExteriorExponent D) ε η) ∧
                                              μ.real
                                                  {x |
                                                    have r :=
                                                      (WriterT.run (evaluate (PEPSProofs.gaussianGraphRows x))).1;
                                                    (|r.bornProbability - q x| > ε * q x ∨
                                                        |r.projectedNorm - n x| > ε * n x) ∨
                                                      ‖↑r.expectation - e x‖ > ε * ‖O‖ ∨
                                                        ‖↑r.connectedCorrelation - corr x‖ > ε} ≤
                                                η
```

### `PEPSProofs.Circuit.joint`

```lean
∀ {Ω : Type} {Γ : Set (PEPSProofs.Circuit.Wire Ω)}
  {P : Ω → TNLean.MPS.AreaLaw.RationalContractionCost.Arithmetic (ℝ × ℝ)}
  {O C : Ω → TNLean.MPS.AreaLaw.RationalContractionCost.Arithmetic ℝ},
  PEPSProofs.Circuit.PairEval Γ P →
    PEPSProofs.Circuit.RealEval Γ O →
      PEPSProofs.Circuit.RealEval Γ C →
        PEPSProofs.Circuit.ObservablesEval Γ fun x =>
          PEPSProofs.FrontierFive.fiveFullObservablesEstimate (P x) (O x) (C x)
```

### `PEPSProofs.Circuit.Builds.capacity`

```lean
∀ {Ω : Type} {Γ Δ : Set (PEPSProofs.Circuit.Wire Ω)} {n : ℕ},
  PEPSProofs.Circuit.Builds Γ n Δ →
    ∃ S,
      S.card ≤ n ∧
        ∀ f ∈ Δ, (∃ c, ∀ (x : Ω), (f x).re = c) ∨ (∃ g ∈ Γ, ∀ (x : Ω), (f x).re = (g x).re) ∨ (fun x => (f x).re) ∈ S
```

### `PEPSProofs.Circuit.reject_one_gate_pair`

```lean
¬PEPSProofs.Circuit.PairEval {fun x => ↑x} fun x => WriterT.mk ((x + 1, x + 2), Multiplicative.ofAdd 1)
```

### `PEPSProofs.Circuit.shared_one_gate_pair`

```lean
PEPSProofs.Circuit.PairEval {fun x => ↑x} fun x => WriterT.mk ((x + 1, x + 1), Multiplicative.ofAdd 1)
```

### `PEPSProofs.Circuit.reject_zero_shift`

```lean
¬PEPSProofs.Circuit.RealEval {fun x => ↑x} fun x => WriterT.mk (x + 1, Multiplicative.ofAdd 0)
```

## `ext:thm:sampler`

### `PEPSProofs.ReadoutBorn.bornSparseSampling`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : NeZero p] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)] {k : ℕ},
  0 < k →
    ∀ (e : Fin k ↪ TNLean.PEPS.TorusVertex L L),
      0 < D →
        1 < p →
          ∀ {r : ℕ},
            2 ≤ r →
              (∀ (i j : Fin k), i ≠ j → r ≤ (TNLean.PEPS.torusGraph L L).dist (e i) (e j)) →
                ∀ {s t ε η : ℝ},
                  0 < s →
                    s < 1 →
                      1 < t →
                        0 < ε →
                          ε < 1 →
                            0 < η →
                              η < 1 →
                                PEPSProofs.ReadoutBorn.bornTiltOrdinaryCost D p s < ⊤ →
                                  PEPSProofs.ReadoutBorn.bornTiltSkippedCost D p s < ⊤ →
                                    PEPSProofs.ReadoutBorn.bornTiltSharpCost D p s < ⊤ →
                                      PEPSProofs.ReadoutBorn.bornTiltMeasuredMultiplier D p s ^ (2 / ↑r) *
                                            (PEPSProofs.ReadoutBorn.bornTiltInteriorWeight D p s +
                                              PEPSProofs.ReadoutBorn.bornTiltRingWeight D p s) <
                                          1 →
                                        have C := PEPSProofs.ReadoutBorn.bornTiltCrossRatioLogConstant D p r s t;
                                        have θ :=
                                          PEPSProofs.ReadoutBorn.bornTiltCrossRatioRate D p r s t
                                            (PEPSProofs.ReadoutBorn.bornTiltReferenceWeight D p r s);
                                        have β := -Real.log θ;
                                        have a := 64 * Real.log ↑D / β;
                                        have C₁ := 24 * C / (1 - θ) ^ 2;
                                        have X := ↑(k * p * (L * L)) / (ε * η);
                                        have radius := PEPSProofs.ReadoutBorn.sharpSparseSamplingRadius L p k C θ ε η;
                                        have μ := PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p;
                                        have P := fun z =>
                                          PEPSProofs.ReadoutBorn.sharpOrderedHistoryMass
                                            (PEPSProofs.gaussianGraphRows z) e;
                                        have Q := fun z =>
                                          PEPSProofs.SequentialSampling.transcript
                                            (fun i h =>
                                              PEPSProofs.SequentialSampling.normalizedMass
                                                (PEPSProofs.ReadoutBorn.sharpSparseOrderedWeight
                                                  (PEPSProofs.gaussianGraphRows z) e radius i h))
                                            k;
                                        have Good := {z | PEPSProofs.SequentialSampling.finiteTV (P z) (Q z) ≤ ε};
                                        have Run := fun A u =>
                                          WriterT.run
                                            (PEPSProofs.ReadoutBorn.countedSharpSparseTranscript A e radius u);
                                        MeasurableSet Good ∧
                                          1 - η ≤ μ.real Good ∧
                                            ↑radius ≤ 1 + 4 / β * Real.log (C₁ * X) ∧
                                              (∀ᵐ (z :
                                                  PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D p) ∂μ,
                                                  ∀ (h : Fin k → Fin p),
                                                    (MeasureTheory.Measure.pi fun x => MeasureTheory.volume)
                                                        {u | (Run (PEPSProofs.gaussianGraphRows z) u).1 = h} =
                                                      ENNReal.ofReal (Q z h)) ∧
                                                ∀ (A : PEPSProofs.SquareTorusRows L D p) (u : Fin k → ↑unitInterval),
                                                  ↑(Multiplicative.toAdd (Run A u).2) ≤
                                                    (6 * ↑p + 26) * C₁ ^ a * ↑(k * p * (L * L)) * X ^ (2 * a)
```

### `PEPSProofs.ReadoutBorn.bornSparseSampling_smallTorus`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : NeZero p] {k : ℕ},
  0 < k →
    ∀ (e : Fin k ↪ TNLean.PEPS.TorusVertex L L),
      L ≤ 2 →
        0 < D →
          1 < p →
            ∀ {r : ℕ} {s t ε η : ℝ},
              0 < s →
                s < 1 →
                  1 < t →
                    0 < ε →
                      ε < 1 →
                        0 < η →
                          η < 1 →
                            PEPSProofs.ReadoutBorn.bornTiltOrdinaryCost D p s < ⊤ →
                              PEPSProofs.ReadoutBorn.bornTiltMeasuredMultiplier D p s ^ (2 / ↑r) *
                                    (PEPSProofs.ReadoutBorn.bornTiltInteriorWeight D p s +
                                      PEPSProofs.ReadoutBorn.bornTiltRingWeight D p s) <
                                  1 →
                                have C := PEPSProofs.ReadoutBorn.bornTiltCrossRatioLogConstant D p r s t;
                                have θ :=
                                  PEPSProofs.ReadoutBorn.bornTiltCrossRatioRate D p r s t
                                    (PEPSProofs.ReadoutBorn.bornTiltReferenceWeight D p r s);
                                have β := -Real.log θ;
                                have a := 64 * Real.log ↑D / β;
                                have C₁ := 24 * C / (1 - θ) ^ 2;
                                have X := ↑(k * p * (L * L)) / (ε * η);
                                have radius := 0;
                                have μ := PEPSProofs.nativeTorusLaw L D p;
                                have P := fun z =>
                                  PEPSProofs.ReadoutBorn.nativeTorusBornMarginal (PEPSProofs.nativeTorusGaussianRows z)
                                    e;
                                have Run := fun A u =>
                                  WriterT.run (PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript A e u);
                                have Q := fun z h =>
                                  ((MeasureTheory.Measure.pi fun x => MeasureTheory.volume)
                                      {u | (Run (PEPSProofs.nativeTorusGaussianRows z) u).1 = h}).toReal;
                                L / 2 ≤ radius + 1 ∧
                                  ↑radius ≤ 1 + 4 / β * Real.log (C₁ * X) ∧
                                    1 - η ≤ μ.real {z | PEPSProofs.SequentialSampling.finiteTV (Q z) (P z) ≤ ε} ∧
                                      (∀ᵐ (z : PEPSProofs.nativeTorusSamples L D p) ∂μ,
                                          ∀ (h : Fin k → Fin p),
                                            (MeasureTheory.Measure.pi fun x => MeasureTheory.volume)
                                                {u | (Run (PEPSProofs.nativeTorusGaussianRows z) u).1 = h} =
                                              ENNReal.ofReal (P z h)) ∧
                                        ∀ (A : PEPSProofs.NativeTorusRows L D p) (u : Fin k → ↑unitInterval),
                                          ↑(Multiplicative.toAdd (Run A u).2) ≤
                                            (6 * ↑p + 26) * C₁ ^ a * ↑(k * p * (L * L)) * X ^ (2 * a)
```

### `PEPSProofs.ReadoutBorn.bornSparseSampling_empty`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : NeZero p] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)]
  (e : Fin 0 ↪ TNLean.PEPS.TorusVertex L L),
  0 < D →
    (∀ᵐ (z :
        PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D
          p) ∂PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p,
        ∀ (h : Fin 0 → Fin p),
          PEPSProofs.ReadoutBorn.sharpOrderedHistoryMass (PEPSProofs.gaussianGraphRows z) e h = 1 ∧
            (MeasureTheory.Measure.pi fun x => MeasureTheory.volume)
                {u |
                  (WriterT.run
                        (PEPSProofs.ReadoutBorn.countedSharpSparseTranscript (PEPSProofs.gaussianGraphRows z) e 0
                          u)).1 =
                    h} =
              1) ∧
      ∀ (A : PEPSProofs.SquareTorusRows L D p) (u : Fin 0 → ↑unitInterval),
        Multiplicative.toAdd (WriterT.run (PEPSProofs.ReadoutBorn.countedSharpSparseTranscript A e 0 u)).2 = 0
```

### `PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript_gaussian_ae`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : NeZero p] {k : ℕ} (e : Fin k ↪ TNLean.PEPS.TorusVertex L L),
  L ≤ 2 →
    0 < D →
      ∀ᵐ (x : PEPSProofs.nativeTorusSamples L D p) ∂PEPSProofs.nativeTorusLaw L D p,
        (∀ (h : Fin k → Fin p),
            (MeasureTheory.Measure.pi fun x => MeasureTheory.volume)
                {u |
                  (WriterT.run
                        (PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript (PEPSProofs.nativeTorusGaussianRows x)
                          e u)).1 =
                    h} =
              ENNReal.ofReal
                (PEPSProofs.ReadoutBorn.nativeTorusBornMarginal (PEPSProofs.nativeTorusGaussianRows x) e h)) ∧
          ∀ (u : Fin k → ↑unitInterval),
            Multiplicative.toAdd
                (WriterT.run
                    (PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript (PEPSProofs.nativeTorusGaussianRows x) e
                      u)).2 ≤
              21 * k * p * (L * L) * D ^ 12
```

### `PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript_gaussian_probability`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : NeZero p] {k : ℕ} (e : Fin k ↪ TNLean.PEPS.TorusVertex L L),
  0 < D →
    ∀ {ε : ℝ},
      0 ≤ ε →
        have μ := PEPSProofs.nativeTorusLaw L D p;
        have Q := fun x h =>
          ((MeasureTheory.Measure.pi fun x => MeasureTheory.volume)
              {u |
                (WriterT.run
                      (PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript (PEPSProofs.nativeTorusGaussianRows x) e
                        u)).1 =
                  h}).toReal;
        μ.real
            {x |
              PEPSProofs.SequentialSampling.finiteTV (Q x)
                  (PEPSProofs.ReadoutBorn.nativeTorusBornMarginal (PEPSProofs.nativeTorusGaussianRows x) e) ≤
                ε} =
          1
```

### `PEPSProofs.ReadoutBorn.countedSharpSparseTranscript_cost`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] [inst_3 : NeZero p] {k : ℕ}
  (A : PEPSProofs.SquareTorusRows L D p) (e : Fin k ↪ TNLean.PEPS.TorusVertex L L) (r : ℕ) (u : Fin k → ↑unitInterval),
  2 ≤ D →
    Multiplicative.toAdd (WriterT.run (PEPSProofs.ReadoutBorn.countedSharpSparseTranscript A e r u)).2 ≤
      k * p * (L * L) * ((6 * p + 26) * D ^ (16 * r + 48))
```

### `PEPSProofs.ReadoutBorn.countedSharpSparseTranscript_polynomial`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] [inst_3 : NeZero p] {k : ℕ},
  0 < k →
    ∀ (A : PEPSProofs.SquareTorusRows L D p) (e : Fin k ↪ TNLean.PEPS.TorusVertex L L) (u : Fin k → ↑unitInterval),
      2 ≤ D →
        ∀ {C θ ε η : ℝ},
          0 < C →
            0 < θ →
              θ < 1 →
                0 < ε →
                  ε ≤ 1 →
                    0 < η →
                      η ≤ 1 →
                        have r := PEPSProofs.ReadoutBorn.sharpSparseSamplingRadius L p k C θ ε η;
                        have β := -Real.log θ;
                        have a := 64 * Real.log ↑D / β;
                        have C₁ := max 1 (24 * C / (1 - θ) ^ 2);
                        ↑(Multiplicative.toAdd
                              (WriterT.run (PEPSProofs.ReadoutBorn.countedSharpSparseTranscript A e r u)).2) ≤
                          (6 * ↑p + 26) * ↑D ^ 64 * C₁ ^ a * ↑(k * p * (L * L)) * (↑(k * p * (L * L)) / (ε * η)) ^ a
```

### `PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript_cost_monomial`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : NeZero p] {k : ℕ} (A : PEPSProofs.NativeTorusRows L D p)
  (e : Fin k ↪ TNLean.PEPS.TorusVertex L L),
  L ≤ 2 →
    0 < D →
      ∀ (u : Fin k → ↑unitInterval),
        Multiplicative.toAdd (WriterT.run (PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript A e u)).2 ≤
          21 * k * p * (L * L) * D ^ 12
```

### `PEPSProofs.Circuit.SamplingEval.minimum`

```lean
∀ {p m : ℕ} [inst : NeZero p] {Ω R : Type} {Γ : Set (PEPSProofs.Circuit.Wire Ω)} {post : (Fin m → Fin p) → R}
  {E : Ω → (Fin m → ↑unitInterval) → TNLean.MPS.AreaLaw.RationalContractionCost.Arithmetic R},
  PEPSProofs.Circuit.SamplingEval Γ post E →
    ∀ (x : Ω) (u : Fin m → ↑unitInterval), m ≤ Multiplicative.toAdd (WriterT.run (E x u)).2
```

### `PEPSProofs.Circuit.sparseSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : NeZero p] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)],
  D ≠ 0 →
    ∀ (e : Fin m ↪ TNLean.PEPS.TorusVertex L L) (r : ℕ),
      PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.rows id fun A =>
        PEPSProofs.ReadoutBorn.countedSharpSparseTranscript A e r
```

### `PEPSProofs.Circuit.smallSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : NeZero p],
  D ≠ 0 →
    2 ≤ p →
      ∀ (e : Fin m ↪ TNLean.PEPS.TorusVertex L L),
        PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.nativeRows id fun A =>
          PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript A e
```

### `PEPSProofs.Circuit.branch_eq`

```lean
∀ {p : ℕ} [inst : NeZero p] (K : PEPSProofs.Circuit.Kernel p) (n : ℕ) (u : Fin n → ↑unitInterval),
  WriterT.run (PEPSProofs.ReadoutBorn.countedCategoricalTranscript K n u) =
    ((PEPSProofs.Circuit.branch K n u).1, Multiplicative.ofAdd (PEPSProofs.Circuit.branch K n u).2)
```

## `ext:thm:densebath`

### `PEPSProofs.ReadoutBorn.denseBath_fixedProfile_log_decay`

```lean
∀ {D p k : ℕ} [inst : NeZero p],
  1 < p →
    0 < k →
      max 64 (11 * k) ≤ D →
        ∃ C β,
          0 < C ∧
            0 < β ∧
              ∀ (L : ℕ) [inst_1 : NeZero L] [inst_2 : Fact (1 < L)] [Fact (2 < L)]
                (X Y : Finset (TNLean.PEPS.TorusVertex L L)),
                PEPSProofs.ReadoutBorn.DenseBathTracedBoxCover k X →
                  Y ⊆ X →
                    ∀ (φ : ↥Y → Fin p → ℂ),
                      (∀ (v : ↥Y), ∑ s, Complex.normSq (φ v s) = 1) →
                        ∀ (U : Finset (TNLean.PEPS.TorusVertex L L)) (v w : TNLean.PEPS.TorusVertex L L),
                          v ≠ w →
                            v ∉ U →
                              w ∉ U →
                                let c := PEPSProofs.ReadoutBorn.denseBathMeasurementCut Y;
                                have μ := PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p;
                                have F := fun z =>
                                  PEPSProofs.ReadoutBorn.denseBathMeanNormalizedWeight c
                                    (PEPSProofs.gaussianGraphRows z) φ;
                                have Q := fun z =>
                                  F z (insert v (insert w U)) * F z U / (F z (insert v U) * F z (insert w U));
                                MeasureTheory.Integrable (fun z => |Real.log (Q z)|) μ ∧
                                  ∫ (z : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D p),
                                      |Real.log (Q z)| ∂μ ≤
                                    C * Real.exp (-β * ↑((TNLean.PEPS.torusGraph L L).dist v w))
```

### `PEPSProofs.ReadoutBorn.denseBath_fixedProfile_theorem`

```lean
∀ {D p k : ℕ} [inst : NeZero p],
  1 < p →
    0 < k →
      max 64 (11 * k) ≤ D →
        ∃ C β,
          0 < C ∧
            0 < β ∧
              ∀ (L : ℕ) [inst_1 : NeZero L] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)]
                (X Y : Finset (TNLean.PEPS.TorusVertex L L)),
                PEPSProofs.ReadoutBorn.DenseBathTracedBoxCover k X →
                  Y ⊆ X →
                    ∀ (φ : ↥Y → Fin p → ℂ),
                      (∀ (v : ↥Y), ∑ s, Complex.normSq (φ v s) = 1) →
                        let c := PEPSProofs.ReadoutBorn.denseBathMeasurementCut Y;
                        PEPSProofs.ReadoutBorn.DenseBathFixedProfileDecay (c.projectedGaussianRows φ) C β ∧
                          ∀ {ε η : ℝ},
                            0 < ε →
                              ε < 1 →
                                0 < η →
                                  η < 1 →
                                    have N := L * L;
                                    have δ := ε / 4;
                                    have q := η / 2;
                                    have r := PEPSProofs.prefixRadius (N * N) C β δ q;
                                    have a := 64 * Real.log ↑D / β;
                                    have μ := PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p;
                                    have Run := fun A =>
                                      WriterT.run (PEPSProofs.ReadoutBorn.denseBathNormApproxArithmetic c A φ ⋯);
                                    have Z := fun A => PEPSProofs.graphSquaredNorm A;
                                    have ZY := fun A => PEPSProofs.projectedStateNorm (c.cutWavefunction A) φ;
                                    have Good :=
                                      {x |
                                        have A := PEPSProofs.gaussianGraphRows x;
                                        |(Run A).1.1 - ZY A| ≤ ε * ZY A ∧
                                          |(Run A).1.2 - ZY A / Z A| ≤ ε * (ZY A / Z A)};
                                    MeasurableSet Good ∧
                                      1 - η ≤ μ.real Good ∧
                                        ↑r ≤
                                            1 +
                                              2 / β *
                                                Real.log (PEPSProofs.prefixRadiusFactor C β * ↑(N * N) / (δ * q)) ∧
                                          ∀ (A : PEPSProofs.SquareTorusRows L D p),
                                            ↑(Multiplicative.toAdd (Run A).2) ≤
                                              (15 * ↑p + 55) * ↑D ^ 64 * PEPSProofs.prefixRadiusFactor C β ^ a * ↑N *
                                                (↑(N * N) / (δ * q)) ^ a
```

### `PEPSProofs.ReadoutBorn.denseBath_countedSampler`

```lean
∀ {D p kBox : ℕ} [inst : NeZero p],
  1 < p →
    0 < kBox →
      max 64 (11 * kBox) ≤ D →
        ∃ C β,
          0 < C ∧
            0 < β ∧
              ∀ (L : ℕ) [inst_1 : NeZero L] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)] {m : ℕ}
                (e : Fin m ↪ TNLean.PEPS.TorusVertex L L) (X : Finset (TNLean.PEPS.TorusVertex L L)),
                PEPSProofs.ReadoutBorn.DenseBathTracedBoxCover kBox X →
                  PEPSProofs.ReadoutBorn.reportedSites e ⊆ X →
                    ∀ (b : TNLean.PEPS.TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
                      {ε η : ℝ},
                      0 < ε →
                        ε < 1 →
                          0 < η →
                            η < 1 →
                              let r := PEPSProofs.ReadoutBorn.sharpSparseSamplingRadius L p m C (Real.exp (-β)) ε η;
                              have hr := ⋯;
                              have W := fun v => PEPSProofs.ReadoutBorn.denseBathBasisUnitary (b v);
                              have μ := PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) D p;
                              μ.real
                                    {z |
                                      ε <
                                        PEPSProofs.SequentialSampling.finiteTV
                                          (PEPSProofs.ReadoutBorn.denseBathOrderedBasisHistoryMass b
                                            (PEPSProofs.gaussianGraphRows z) e)
                                          (PEPSProofs.ReadoutBorn.countedDenseBathTranscriptMassInBasis W
                                            (PEPSProofs.gaussianGraphRows z) e hr)} ≤
                                  η ∧
                                m ≤ L * L ∧
                                  ∀ (A : PEPSProofs.SquareTorusRows L D p) (u : Fin m → ↑unitInterval),
                                    ↑(Multiplicative.toAdd
                                          (WriterT.run
                                              (PEPSProofs.ReadoutBorn.countedDenseBathTranscriptInBasis W A e hr
                                                u)).2) ≤
                                      ↑(PEPSProofs.ReadoutBorn.denseBathBasisRowsCount L D p) +
                                        PEPSProofs.ReadoutBorn.denseBathSamplingPolynomial L D p m C β ε η
```

### `PEPSProofs.Circuit.densePair`

```lean
∀ {L D p : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] [inst_3 : NeZero p],
  D ≠ 0 →
    ∀ (c : PEPSProofs.FrontierFive.Cut (TNLean.PEPS.torusGraph L L)) (φ : ↥c.removed → Fin p → ℂ) {r : ℕ} (hr : 0 < r),
      PEPSProofs.Circuit.PairEval PEPSProofs.Circuit.rows fun A =>
        PEPSProofs.ReadoutBorn.denseBathNormApproxArithmetic c A φ hr
```

### `PEPSProofs.Circuit.denseSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : NeZero p] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)],
  D ≠ 0 →
    ∀ (e : Fin m ↪ TNLean.PEPS.TorusVertex L L) {r : ℕ} (hr : 0 < r),
      PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.rows id fun A =>
        PEPSProofs.ReadoutBorn.countedDenseBathTranscript A e hr
```

### `PEPSProofs.Circuit.denseBasisSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] [inst_3 : NeZero p],
  D ≠ 0 →
    ∀ (e : Fin m ↪ TNLean.PEPS.TorusVertex L L) (W : TNLean.PEPS.TorusVertex L L → ↥(Matrix.unitaryGroup (Fin p) ℂ))
      {r : ℕ} (hr : 0 < r),
      PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.rows id fun A =>
        PEPSProofs.ReadoutBorn.countedDenseBathTranscriptInBasis W A e hr
```

## `ext:thm:checkerboardsixqubits`

### `PEPSProofs.ReadoutBorn.checkerboard_joint_all_parameters`

```lean
∀ {D p : ℕ} [inst : NeZero p],
  1 < p →
    6 ≤ D →
      ∃ C β,
        0 < C ∧
          0 < β ∧
            ∀ (n : ℕ) [inst_1 : NeZero n] [inst_2 : Fact (1 < n)] [inst_3 : Fact (2 < n)] (hEven : 2 ∣ n)
              (phase : ZMod 2),
              PEPSProofs.ReadoutBorn.CheckerboardJointGuarantee n D p
                {v | PEPSProofs.ReadoutBorn.checkerboardSevenBlack hEven phase v = true} C β
```

### `PEPSProofs.ReadoutBorn.checkerboard_joint_paper`

```lean
PEPSProofs.ReadoutBorn.CheckerboardPaperStatement
```

### `PEPSProofs.Circuit.checkerSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : NeZero p] [inst_2 : Fact (1 < L)] [inst_3 : Fact (2 < L)],
  D ≠ 0 →
    ∀ (e : Fin m ↪ TNLean.PEPS.TorusVertex L L) (r : ℕ),
      PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.rows id fun A =>
        PEPSProofs.ReadoutBorn.countedCheckerboardTranscript A e r
```

### `PEPSProofs.Circuit.checkerBasisSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] [inst_3 : NeZero p],
  D ≠ 0 →
    ∀ (e : Fin m ↪ TNLean.PEPS.TorusVertex L L)
      (b : TNLean.PEPS.TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p))) (r : ℕ),
      PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.rows id fun A =>
        PEPSProofs.ReadoutBorn.countedCheckerboardTranscriptInBasis b A e r
```

### `PEPSProofs.Circuit.adaptiveSampler`

```lean
∀ {L D p m : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] [inst_3 : NeZero p]
  {color : Set (TNLean.PEPS.TorusVertex L L)}
  (Q : PEPSProofs.ReadoutBorn.CheckerboardAdaptiveProtocol (TNLean.PEPS.TorusVertex L L) p m color),
  D ≠ 0 →
    ∀ (r : ℕ),
      PEPSProofs.Circuit.SamplingEval PEPSProofs.Circuit.rows (PEPSProofs.SequentialSampling.stoppedRecord Q.stop)
        fun A => Q.countedRun A r
```

## `bias:thm:constant`

### `PEPSProofs.BiasConstant.fixed_bias`

```lean
∃ C,
  0 < C ∧
    ∀ (m : ℕ) (hm : 4 ≤ m) (μ : ℂ) (σ ε η : ℝ),
      0 < σ → 6 ≤ ‖μ‖ / σ → 0 < ε → ε < 1 → 0 < η → η < 1 → PEPSProofs.BiasConstant.Guarantee m C μ σ ε η
```

### `PEPSProofs.Circuit.bias`

```lean
∀ {L : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (C : ℕ) (ε η : ℝ),
  PEPSProofs.Circuit.RealEval PEPSProofs.Circuit.nativeRows (PEPSProofs.BiasConstant.algorithm C ε η)
```

## `thm:phase`

### `PEPSProofs.thmPhase`

```lean
∀ {V : Type u_1} [inst : Fintype V] [inst_1 : LinearOrder V] {G : SimpleGraph V} [inst_2 : DecidableRel G.Adj] {D : ℕ},
  0 < D →
    ∫ (A : PEPSProofs.gaussianGraphSamples G D 2),
        √(PEPSProofs.graphSquaredNorm (PEPSProofs.gaussianGraphRows A) /
            PEPSProofs.phaseGraphAbsolute A) ∂PEPSProofs.gaussianGraphLaw G D 2 ≤
      Real.pi ^ (↑(Fintype.card V) / 2) * ↑D ^ (-↑(Fintype.card (ManyBody.Edge G)) / 2)
```

### `PEPSProofs.thmPhase_labelled`

```lean
∀ {V : Type u_1} {E : Type u_2} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype E]
  [inst_3 : DecidableEq E] {D : ℕ} (endpoint : E × Bool → V),
  0 < D →
    have restrict := PEPSProofs.phaseLabelledRestrict✝ endpoint;
    (∫ (A : (v : V) → QICLean.ComplexGaussian.Sample (Fin 2 × (PEPSProofs.PhaseHalfEdge endpoint v → Fin D))),
        √(PEPSProofs.phaseGaussianSquaredNorm restrict A /
            PEPSProofs.phaseGaussianAbsolute restrict
              A) ∂PEPSProofs.phaseGaussianLaw fun v => PEPSProofs.PhaseHalfEdge endpoint v → Fin D) ≤
      Real.pi ^ (↑(Fintype.card V) / 2) * ↑D ^ (-↑(Fintype.card E) / 2)
```

### `PEPSProofs.thmPhase_torus`

```lean
∀ {L D : ℕ} [inst : NeZero L],
  2 ≤ D →
    have γ := Real.log (↑D ^ 2 / Real.pi);
    0 < γ ∧
      (PEPSProofs.nativeTorusLaw L D 2).real
          {A |
            PEPSProofs.nativeTorusSquaredNorm (PEPSProofs.nativeTorusGaussianRows A) / PEPSProofs.phaseTorusAbsolute A >
              Real.exp (-(γ * ↑(L * L)) / 2)} ≤
        Real.exp (-(γ * ↑(L * L)) / 4)
```

## `thm:invertiblegrouping`

### `PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed`

```lean
∀ (p D B : ℕ),
  2 ≤ p →
    2 ≤ D →
      1 ≤ B →
        ∃ c > 0,
          ∃ c' > 0,
            ∃ L₀,
              ∀ (L : ℕ),
                L₀ ≤ L →
                  ∀ [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_1),
                    (QICLean.ComplexGaussian.law
                            (TNLean.PEPS.TorusVertex L L × PEPSProofs.GaugeGrouping.TorusEntry p D)).real
                        (PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels B (Real.exp (-c * ↑L ^ 2))) ≤
                      Real.exp (-c' * ↑L ^ 2)
```

### `PEPSProofs.GaugeGrouping.torusGaugeGrouping_growing`

```lean
∀ (p D : ℕ),
  2 ≤ p →
    2 ≤ D →
      ∀ (budget : ℕ → ℕ),
        (∀ (n : ℕ), 1 ≤ budget n) →
          Filter.Tendsto (fun n => ↑(budget n) * Real.log (Real.log ↑n) / Real.log ↑n) Filter.atTop (nhds 0) →
            ∃ g,
              (∀ᶠ (n : ℕ) in Filter.atTop, 0 < g n) ∧
                Filter.Tendsto (fun n => Real.log (g n) / Real.log ↑n) Filter.atTop (nhds 1) ∧
                  ∃ L₀,
                    ∀ (L : ℕ),
                      L₀ ≤ L →
                        ∀ [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_1),
                          1 - Real.exp (-g (L ^ 2) / 4) ≤
                            (QICLean.ComplexGaussian.law
                                  (TNLean.PEPS.TorusVertex L L × PEPSProofs.GaugeGrouping.TorusEntry p D)).real
                              (PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels (budget (L ^ 2)) (2 ^ (-g (L ^ 2))))ᶜ
```

### `PEPSProofs.GaugeGrouping.torusLargeSignEvent_eq_sSup`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_1) (B : ℕ) {v : ℝ},
  0 ≤ v →
    PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels B v =
      {x |
        v <
          sSup
            {s |
              ∃ block G,
                PEPSProofs.GaugeGrouping.BlockComponentsBounded (TNLean.PEPS.torusGraph L L) block B ∧
                  s = PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G}}
```

### `PEPSProofs.GaugeGrouping.isOpen_torusLargeSignEvent`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_1) (B : ℕ) {v : ℝ},
  0 ≤ v → IsOpen (PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels B v)
```

### `PEPSProofs.GaugeGrouping.torusPairedIdeal_success_bounds`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {M : ℕ},
  0 < M →
    ∀ (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D) (block : TNLean.PEPS.TorusVertex L L → Labels)
      (G : PEPSProofs.GaugeGrouping.TorusGauge L D) (proposal : PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord block)),
      (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block),
          (proposal j).toReal =
            |PEPSProofs.GaugeGrouping.torusPairedWeight x block G j| /
              ∑ k, |PEPSProofs.GaugeGrouping.torusPairedWeight x block G k|) →
        0 < PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G →
          PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G ≤ 1 / 2 →
            ∀ {ε : ℝ},
              0 < ε →
                ε < 1 →
                  have s := PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G;
                  have probability :=
                    PEPSProofs.GaugeGrouping.idealProposalSuccessProbability M
                      (PEPSProofs.GaugeGrouping.torusPairedWeight x block G) proposal ε;
                  ((1 + ε) * ↑M * s < 1 → probability = 0) ∧
                    ∀ (δ : ℝ), 0 < δ → δ < 2 → ↑M ≤ s ^ (-2 + δ) → probability ≤ 3 * √s + 2 * s ^ (δ / 2)
```

### `PEPSProofs.GaugeGrouping.torusPairedIdeal_success_le_exp`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {M B : ℕ},
  0 < M →
    ∀ (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D) (block : TNLean.PEPS.TorusVertex L L → Labels)
      (G : PEPSProofs.GaugeGrouping.TorusGauge L D),
      PEPSProofs.GaugeGrouping.BlockComponentsBounded (TNLean.PEPS.torusGraph L L) block B →
        ∀ (proposal : PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord block)),
          (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block),
              (proposal j).toReal =
                |PEPSProofs.GaugeGrouping.torusPairedWeight x block G j| /
                  ∑ k, |PEPSProofs.GaugeGrouping.torusPairedWeight x block G k|) →
            0 < PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G →
              ∀ {ε δ b : ℝ},
                0 < ε →
                  ε < 1 →
                    0 < δ →
                      δ < 2 →
                        Real.log 2 ≤ b →
                          x ∉ PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels B (Real.exp (-b)) →
                            ↑M ≤ Real.exp ((2 - δ) * b) →
                              PEPSProofs.GaugeGrouping.idealProposalSuccessProbability M
                                  (PEPSProofs.GaugeGrouping.torusPairedWeight x block G) proposal ε ≤
                                3 * Real.exp (-b / 2) + 2 * Real.exp (-b * (δ / 2))
```

### `PEPSProofs.GaugeGrouping.torusPairedImportanceSample_conditionalMean`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {Ω : Type u_2}
  [mΩ : MeasurableSpace Ω] [inst_3 : StandardBorelSpace Ω] {μ : MeasureTheory.Measure Ω}
  [inst_4 : MeasureTheory.IsProbabilityMeasure μ] (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D),
  ∀ past ≤ mΩ,
    ∀ (block : Ω → TNLean.PEPS.TorusVertex L L → Labels) (G : Ω → PEPSProofs.GaugeGrouping.TorusGauge L D)
      (q : (ω : Ω) → PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord (block ω))),
      (∀ (ω : Ω) (j : PEPSProofs.GaugeGrouping.TorusPairedRecord (block ω)), 0 < ((q ω) j).toReal) →
        ∀ (X : Ω → ℝ),
          Measurable X →
            MeasureTheory.Integrable X μ →
              (∀ᵐ (ω : Ω) ∂μ,
                  MeasureTheory.Measure.map X ((ProbabilityTheory.condExpKernel μ past) ω) =
                    MeasureTheory.Measure.map
                      (fun j => PEPSProofs.GaugeGrouping.torusPairedWeight x (block ω) (G ω) j / ((q ω) j).toReal)
                      (q ω).toMeasure) →
                μ[X | past] =ᵐ[μ] fun x_1 => PEPSProofs.GaugeGrouping.torusGaugeNormSq x
```

### `PEPSProofs.GaugeGrouping.torusAdaptiveSampling_relativeMSE`

```lean
∀ {L p D B : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {Ω : Type u_2}
  [mΩ : MeasurableSpace Ω] [inst_3 : StandardBorelSpace Ω] {μ : MeasureTheory.Measure Ω}
  [inst_4 : MeasureTheory.IsProbabilityMeasure μ] (M : ℕ),
  0 < M →
    ∀ (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D),
      0 < PEPSProofs.GaugeGrouping.torusGaugeNormSq x →
        ∀ {s : ℝ},
          0 < s →
            s ≤ 1 →
              x ∉ PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels B s →
                ∀ (past : ℕ → MeasurableSpace Ω),
                  (∀ i < M, past i ≤ mΩ) →
                    ∀ (block : ℕ → Ω → TNLean.PEPS.TorusVertex L L → Labels)
                      (G : ℕ → Ω → PEPSProofs.GaugeGrouping.TorusGauge L D),
                      (∀ i < M,
                          ∀ (ω : Ω),
                            PEPSProofs.GaugeGrouping.BlockComponentsBounded (TNLean.PEPS.torusGraph L L) (block i ω)
                              B) →
                        ∀ (q : (i : ℕ) → (ω : Ω) → PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord (block i ω))),
                          (∀ (i : ℕ) (ω : Ω) (j : PEPSProofs.GaugeGrouping.TorusPairedRecord (block i ω)),
                              0 < ((q i ω) j).toReal) →
                            ∀ (X : ℕ → Ω → ℝ),
                              (∀ i < M, Measurable (X i)) →
                                (∀ (j i : ℕ), j < i → i < M → Measurable (X j)) →
                                  (∀ i < M,
                                      ∀ᵐ (ω : Ω) ∂μ,
                                        MeasureTheory.Measure.map (X i)
                                            ((ProbabilityTheory.condExpKernel μ (past i)) ω) =
                                          MeasureTheory.Measure.map
                                            (fun j =>
                                              PEPSProofs.GaugeGrouping.torusPairedWeight x (block i ω) (G i ω) j /
                                                ((q i ω) j).toReal)
                                            (q i ω).toMeasure) →
                                    ENNReal.ofReal ((s⁻¹ ^ 2 - 1) / ↑M) ≤
                                      ∫⁻ (ω : Ω),
                                        ENNReal.ofReal
                                          ((((∑ i ∈ Finset.range M, X i ω) / ↑M -
                                                PEPSProofs.GaugeGrouping.torusGaugeNormSq x) /
                                              PEPSProofs.GaugeGrouping.torusGaugeNormSq x) ^
                                            2) ∂μ
```

### `PEPSProofs.GaugeGrouping.torusGaugeNormSq_ae_pos`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)],
  2 ≤ p →
    2 ≤ D →
      ∀ᵐ (x :
        PEPSProofs.GaugeGrouping.TorusGaugeSample L p
          D) ∂QICLean.ComplexGaussian.law (TNLean.PEPS.TorusVertex L L × PEPSProofs.GaugeGrouping.TorusEntry p D),
        0 < PEPSProofs.GaugeGrouping.torusGaugeNormSq x
```

### `PEPSProofs.GaugeGrouping.nativeGaugeTensor_stateCoeff`

```lean
∀ {V : Type u_1} [inst : Fintype V] [inst_1 : LinearOrder V] {Γ : SimpleGraph V} [inst_2 : DecidableRel Γ.Adj] {D p : ℕ}
  (G : ManyBody.Edge Γ → (Matrix (Fin D) (Fin D) ℂ)ˣ) (A : (v : V) → (TNLean.PEPS.IncidentEdge Γ v → Fin D) → Fin p → ℂ)
  (σ : V → Fin p),
  TNLean.PEPS.stateCoeff (PEPSProofs.GaugeGrouping.nativeGaugeTensor G A) σ = TNLean.PEPS.graphBondNetwork A σ
```

### `PEPSProofs.GaugeGrouping.nativeGaugeAmplitude_eq_literal`

```lean
∀ {V : Type u_1} [inst : Fintype V] [inst_1 : LinearOrder V] {Γ : SimpleGraph V} [inst_2 : DecidableRel Γ.Adj] {D p : ℕ}
  (G : ManyBody.Edge Γ → (Matrix (Fin D) (Fin D) ℂ)ˣ) (S : Finset (ManyBody.Edge Γ))
  (A : (v : V) → (TNLean.PEPS.IncidentEdge Γ v → Fin D) → Fin p → ℂ) (j : ↥S → Fin D) (σ : V → Fin p),
  PEPSProofs.GaugeGrouping.nativeGaugeAmplitude G S A j σ =
    TNLean.PEPS.graphInsertedBondNetwork (PEPSProofs.GaugeGrouping.selectedGaugeProjectors (fun x => 1) S j)
      (PEPSProofs.GaugeGrouping.nativeGaugeTensor G A).component σ
```

### `PEPSProofs.GaugeGrouping.torusRealGroupedSign_eq_paired`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_2}
  (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D) (block : TNLean.PEPS.TorusVertex L L → Labels)
  (G : PEPSProofs.GaugeGrouping.TorusGauge L D),
  PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G =
    (∑ a, PEPSProofs.GaugeGrouping.torusPairedWeight x block G a) /
      ∑ a, |PEPSProofs.GaugeGrouping.torusPairedWeight x block G a|
```

### `PEPSProofs.GaugeGrouping.torusRealGroupedSign_pos`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1}
  (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D),
  0 < PEPSProofs.GaugeGrouping.torusGaugeNormSq x →
    ∀ (block : TNLean.PEPS.TorusVertex L L → Labels) (G : PEPSProofs.GaugeGrouping.TorusGauge L D),
      0 < PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G
```

### `PEPSProofs.GaugeGrouping.torusPairedEstimate_mean_variance`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {M : ℕ},
  0 < M →
    ∀ (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D) (block : TNLean.PEPS.TorusVertex L L → Labels)
      (G : PEPSProofs.GaugeGrouping.TorusGauge L D) (q : PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord block)),
      (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block),
          PEPSProofs.GaugeGrouping.torusPairedWeight x block G j ≠ 0 → 0 < (q j).toReal) →
        have μ := MeasureTheory.Measure.pi fun x => q.toMeasure;
        have X := PEPSProofs.GaugeGrouping.torusPairedEstimate M x block G q;
        ∫ (ω : Fin M → PEPSProofs.GaugeGrouping.TorusPairedRecord block), X ω ∂μ =
            PEPSProofs.GaugeGrouping.torusGaugeNormSq x ∧
          ProbabilityTheory.variance X μ / PEPSProofs.GaugeGrouping.torusGaugeNormSq x ^ 2 =
            PEPSProofs.GaugeGrouping.torusPairedRelativeMSE M x block G q
```

### `PEPSProofs.GaugeGrouping.torusPaired_relative_variance`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {M : ℕ},
  0 < M →
    ∀ (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D),
      0 < PEPSProofs.GaugeGrouping.torusGaugeNormSq x →
        ∀ (block : TNLean.PEPS.TorusVertex L L → Labels) (G : PEPSProofs.GaugeGrouping.TorusGauge L D)
          (q : PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord block)),
          (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block),
              PEPSProofs.GaugeGrouping.torusPairedWeight x block G j ≠ 0 → 0 < (q j).toReal) →
            have s := PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G;
            have w := PEPSProofs.GaugeGrouping.torusPairedWeight x block G;
            (s⁻¹ ^ 2 - 1) / ↑M ≤ PEPSProofs.GaugeGrouping.torusPairedRelativeMSE M x block G q ∧
              ((∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block), (q j).toReal = |w j| / ∑ k, |w k|) →
                PEPSProofs.GaugeGrouping.torusPairedRelativeMSE M x block G q = (s⁻¹ ^ 2 - 1) / ↑M)
```

### `PEPSProofs.GaugeGrouping.torusPairedIdeal_exists`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1}
  (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D),
  0 < PEPSProofs.GaugeGrouping.torusGaugeNormSq x →
    ∀ (block : TNLean.PEPS.TorusVertex L L → Labels) (G : PEPSProofs.GaugeGrouping.TorusGauge L D),
      have w := PEPSProofs.GaugeGrouping.torusPairedWeight x block G;
      ∃ q,
        (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block), (q j).toReal = |w j| / ∑ k, |w k|) ∧
          (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block), w j ≠ 0 → 0 < (q j).toReal) ∧
            ∀ (M : ℕ),
              0 < M →
                PEPSProofs.GaugeGrouping.torusPairedRelativeMSE M x block G q =
                    ((PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G)⁻¹ ^ 2 - 1) / ↑M ∧
                  ∀ (r : PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord block)),
                    (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block), w j ≠ 0 → 0 < (r j).toReal) →
                      ProbabilityTheory.variance (PEPSProofs.GaugeGrouping.torusPairedEstimate M x block G q)
                          (MeasureTheory.Measure.pi fun x => q.toMeasure) ≤
                        ProbabilityTheory.variance (PEPSProofs.GaugeGrouping.torusPairedEstimate M x block G r)
                          (MeasureTheory.Measure.pi fun x => r.toMeasure)
```

### `PEPSProofs.GaugeGrouping.measurableSet_torusGaugeSamplingEvent`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_2) (B : ℕ) (b : ℝ),
  MeasurableSet (PEPSProofs.GaugeGrouping.torusGaugeSamplingEvent Labels B b)
```

### `PEPSProofs.GaugeGrouping.torusGaugeSamplingEvent_measure`

```lean
∀ {L p D : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_2) (B : ℕ) (b : ℝ),
  2 ≤ p →
    2 ≤ D →
      (QICLean.ComplexGaussian.law (TNLean.PEPS.TorusVertex L L × PEPSProofs.GaugeGrouping.TorusEntry p D)).real
          (PEPSProofs.GaugeGrouping.torusGaugeSamplingEvent Labels B b) =
        1 -
          (QICLean.ComplexGaussian.law (TNLean.PEPS.TorusVertex L L × PEPSProofs.GaugeGrouping.TorusEntry p D)).real
            (PEPSProofs.GaugeGrouping.torusLargeSignEvent Labels B (Real.exp (-b)))
```

### `PEPSProofs.GaugeGrouping.torusAdaptiveSampling_relativeMSE_exp`

```lean
∀ {L p D B : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {Labels : Type u_1} {Ω : Type u_2}
  [mΩ : MeasurableSpace Ω] [inst_3 : StandardBorelSpace Ω] {μ : MeasureTheory.Measure Ω}
  [inst_4 : MeasureTheory.IsProbabilityMeasure μ] (M : ℕ),
  0 < M →
    ∀ (x : PEPSProofs.GaugeGrouping.TorusGaugeSample L p D) {b : ℝ},
      0 ≤ b →
        x ∈ PEPSProofs.GaugeGrouping.torusGaugeSamplingEvent Labels B b →
          ∀ (past : ℕ → MeasurableSpace Ω),
            (∀ i < M, past i ≤ mΩ) →
              ∀ (block : ℕ → Ω → TNLean.PEPS.TorusVertex L L → Labels)
                (G : ℕ → Ω → PEPSProofs.GaugeGrouping.TorusGauge L D),
                (∀ i < M,
                    ∀ (ω : Ω),
                      PEPSProofs.GaugeGrouping.BlockComponentsBounded (TNLean.PEPS.torusGraph L L) (block i ω) B) →
                  ∀ (q : (i : ℕ) → (ω : Ω) → PMF (PEPSProofs.GaugeGrouping.TorusPairedRecord (block i ω))),
                    (∀ (i : ℕ) (ω : Ω) (j : PEPSProofs.GaugeGrouping.TorusPairedRecord (block i ω)),
                        0 < ((q i ω) j).toReal) →
                      ∀ (X : ℕ → Ω → ℝ),
                        (∀ i < M, Measurable (X i)) →
                          (∀ (j i : ℕ), j < i → i < M → Measurable (X j)) →
                            (∀ i < M,
                                ∀ᵐ (ω : Ω) ∂μ,
                                  MeasureTheory.Measure.map (X i) ((ProbabilityTheory.condExpKernel μ (past i)) ω) =
                                    MeasureTheory.Measure.map
                                      (fun j =>
                                        PEPSProofs.GaugeGrouping.torusPairedWeight x (block i ω) (G i ω) j /
                                          ((q i ω) j).toReal)
                                      (q i ω).toMeasure) →
                              ENNReal.ofReal ((Real.exp (2 * b) - 1) / ↑M) ≤
                                ∫⁻ (ω : Ω),
                                  ENNReal.ofReal
                                    ((((∑ i ∈ Finset.range M, X i ω) / ↑M -
                                          PEPSProofs.GaugeGrouping.torusGaugeNormSq x) /
                                        PEPSProofs.GaugeGrouping.torusGaugeNormSq x) ^
                                      2) ∂μ
```

### `PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed_sampling`

```lean
∀ (p D B : ℕ),
  2 ≤ p →
    2 ≤ D →
      1 ≤ B →
        ∃ c > 0,
          ∃ c' > 0,
            ∃ L₀,
              ∀ (L : ℕ),
                L₀ ≤ L →
                  ∀ [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] (Labels : Type u_2),
                    have b := c * ↑L ^ 2;
                    have good := PEPSProofs.GaugeGrouping.torusGaugeSamplingEvent Labels B b;
                    Real.log 2 ≤ b ∧
                      MeasurableSet good ∧
                        1 - Real.exp (-c' * ↑L ^ 2) ≤
                            (QICLean.ComplexGaussian.law
                                  (TNLean.PEPS.TorusVertex L L × PEPSProofs.GaugeGrouping.TorusEntry p D)).real
                              good ∧
                          ∀ x ∈ good,
                            ∀ (block : TNLean.PEPS.TorusVertex L L → Labels)
                              (G : PEPSProofs.GaugeGrouping.TorusGauge L D),
                              PEPSProofs.GaugeGrouping.BlockComponentsBounded (TNLean.PEPS.torusGraph L L) block B →
                                have s := PEPSProofs.GaugeGrouping.torusRealGroupedSign x block G;
                                have w := PEPSProofs.GaugeGrouping.torusPairedWeight x block G;
                                0 < s ∧
                                  s ≤ Real.exp (-b) ∧
                                    ∃ q,
                                      (∀ (j : PEPSProofs.GaugeGrouping.TorusPairedRecord block),
                                          (q j).toReal = |w j| / ∑ k, |w k|) ∧
                                        ∀ (M : ℕ),
                                          0 < M →
                                            PEPSProofs.GaugeGrouping.torusPairedRelativeMSE M x block G q =
                                                (s⁻¹ ^ 2 - 1) / ↑M ∧
                                              ∀ (ε : ℝ),
                                                0 < ε →
                                                  ε < 1 →
                                                    have P :=
                                                      PEPSProofs.GaugeGrouping.idealProposalSuccessProbability M w q ε;
                                                    ((1 + ε) * ↑M * s < 1 → P = 0) ∧
                                                      (∀ (δ : ℝ),
                                                          0 < δ →
                                                            δ < 2 → ↑M ≤ s ^ (-2 + δ) → P ≤ 3 * √s + 2 * s ^ (δ / 2)) ∧
                                                        ∀ (δ : ℝ),
                                                          0 < δ →
                                                            δ < 2 →
                                                              ↑M ≤ Real.exp ((2 - δ) * b) →
                                                                P ≤ 3 * Real.exp (-b / 2) + 2 * Real.exp (-b * (δ / 2))
```

## `amp:thm:finitepowers`

### `PEPSProofs.AmplitudeFinitePowers.finite_powers`

```lean
∀ (h : ℕ),
  (∃ D₀ c C,
      0 < c ∧
        0 < C ∧
          ∀ (D : ℕ),
            D₀ ≤ D →
              ∀ (L : ℕ) [inst : NeZero L] [inst_1 : Fact (1 < L)] (t : PEPSProofs.AmplitudeFinitePowers.Domain L),
                have b := c * Real.exp (-C * ↑t.size / ↑D ^ h);
                b ≤
                    ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                      1 - t.P D x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D ∧
                  b ≤
                    ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                      t.error D x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D) ∧
    (∀ᶠ (D : ℕ) in Filter.atTop,
        ∀ (L : ℕ) [inst : NeZero L] [inst_1 : Fact (1 < L)],
          (∀ (v w : TNLean.PEPS.TorusVertex L L),
              6 ≤ L →
                v ≠ w →
                  ¬(TNLean.PEPS.torusGraph L L).Adj v w →
                    L ^ 2 ≤ D ^ h →
                      1 <
                        ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                          PEPSProofs.AmplitudeFinitePowers.pairError v w
                            x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D) ∧
            ∀ (r : ℕ),
              1 ≤ r →
                4 * r < L →
                  r ^ 2 ≤ D ^ h →
                    1 <
                        ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                          PEPSProofs.AmplitudeFinitePowers.lastError r
                            x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D ∧
                      1 / 4 < PEPSProofs.AmplitudeFinitePowers.signedGap L D r) ∧
      ∀ (ε : ℝ),
        0 < ε →
          ∀ᶠ (D : ℕ) in Filter.atTop,
            ∀ (L : ℕ) [inst : NeZero L] [inst_1 : Fact (1 < L)],
              (∀ (t : PEPSProofs.AmplitudeFinitePowers.Domain L),
                  t.size ≤ D ^ h →
                    (0 ≤
                          ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                            t.P D x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D ∧
                        ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                            t.P D x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D <
                          ε) ∧
                      2 - ε <
                          ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                            t.error D x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D ∧
                        ∫ (x : PEPSProofs.gaussianGraphSamples (TNLean.PEPS.torusGraph L L) D 1),
                            t.error D x ∂PEPSProofs.AmplitudeFinitePowers.Domain.law L D ≤
                          2) ∧
                ∀ (r : ℕ),
                  1 ≤ r →
                    4 * r < L →
                      2 * r * (r + 1) ≤ D ^ h →
                        |PEPSProofs.AmplitudeFinitePowers.signedGap L D r - Real.eulerMascheroniConstant| < ε
```

## `thm:striplog`

### `PEPSProofs.StripLog.stripLog`

```lean
∀ {L : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)] {η : ℝ},
  0 < η →
    η < 1 →
      have N := L * L;
      (∀ (A : PEPSProofs.SquareTorusRows L 2 2),
          Multiplicative.toAdd (WriterT.run (PEPSProofs.StripLog.evaluateLogNorm A)).2 ≤ 2500 * N ^ 9) ∧
        (PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) 2 2).real
            {x |
              |(WriterT.run (PEPSProofs.StripLog.evaluateLogNorm (PEPSProofs.gaussianGraphRows x))).1 -
                      Real.log (PEPSProofs.graphSquaredNorm (PEPSProofs.gaussianGraphRows x))| /
                  ↑N >
                2 / Real.log ↑N + Real.log (2 / η) / ↑N} ≤
          η
```

### `PEPSProofs.Circuit.stripLogEval`

```lean
∀ {L : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [inst_2 : Fact (2 < L)],
  PEPSProofs.Circuit.LogEval PEPSProofs.Circuit.rows PEPSProofs.StripLog.evaluateLogNorm
    (PEPSProofs.StripLog.separatorSites L (PEPSProofs.StripLog.logarithmicWidth L)).card
```

### `PEPSProofs.Circuit.stripArithmetic`

```lean
∀ {L : ℕ} [inst : NeZero L] [inst_1 : Fact (1 < L)] [Fact (2 < L)],
  have N := L * L;
  ∃ E,
    PEPSProofs.Circuit.RealCost PEPSProofs.Circuit.rows (2506 * N ^ 9) E ∧
      ∀ (η : ℝ),
        0 < η →
          η < 1 →
            (PEPSProofs.gaussianGraphLaw (TNLean.PEPS.torusGraph L L) 2 2).real
                {x |
                  |E (PEPSProofs.gaussianGraphRows x) -
                          Real.log (PEPSProofs.graphSquaredNorm (PEPSProofs.gaussianGraphRows x))| /
                      ↑N >
                    2 / Real.log ↑N + Real.log (8 / η) / ↑N} ≤
              η
```

## `thm:signedlocalproducts`

### `PEPSProofs.SignedLocalProduct.signed_local_products`

```lean
∀ (K r : ℕ → ℕ) (A : (n : ℕ) → PEPSProofs.nativeTorusSamples (n + 1) 2 2 → ℂ),
  (∀ (n : ℕ) [inst : Fact (1 < n + 1)], PEPSProofs.SignedLocalProduct.IsLocalSum (K n) (r n) (A n)) →
    (∀ᶠ (n : ℕ) in Filter.atTop, 1 ≤ K n) →
      ((fun n => ↑(r n)) =o[Filter.atTop] fun n => Real.log ↑((n + 1) ^ 2) / Real.log (Real.log ↑((n + 1) ^ 2))) →
        ((fun n => ↑(K n) ^ 2 * (↑(r n) + 1)) =o[Filter.atTop] fun n => Real.log ↑((n + 1) ^ 2)) →
          (∀ (ε : ℝ),
              0 < ε →
                ε < 1 →
                  Filter.Tendsto
                    (fun n =>
                      (PEPSProofs.nativeTorusLaw (n + 1) 2 2).real
                        {ω | PEPSProofs.signedLocalRelativeError n (A n) ω < ε})
                    Filter.atTop (nhds 0)) ∧
            1 ≤
              Filter.liminf
                (fun n =>
                  ∫⁻ (ω : PEPSProofs.nativeTorusSamples (n + 1) 2 2),
                    ENNReal.ofReal
                      (PEPSProofs.signedLocalRelativeError n (A n) ω) ∂PEPSProofs.nativeTorusLaw (n + 1) 2 2)
                Filter.atTop
```
