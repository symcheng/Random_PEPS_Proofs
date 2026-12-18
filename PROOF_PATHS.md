# Fourteen paths through the Lean proofs

Each list starts at a reviewed entry. Each theorem directly references the next
in its type or proof. Each path is a shortest witness to the final project module.
It illustrates one part of the result. See the [statement review](lean/MAIN_THEOREMS.md)
for all clauses and the [explorer](DEPENDENCIES.html) for other paths.

## 1. Actual-prefix locality ⇒ norm

[`thm:A`](lean/MAIN_THEOREMS.md#L47)

1. [`PEPSProofs.thmA`](lean/PEPSProofs/TorusNativeTheorem.lean#L130)
2. [`PEPSProofs.nativePrefixArithmetic_probability`](lean/PEPSProofs/TorusNativeTheorem.lean#L49)
3. [`PEPSProofs.torus_gaussian_prefix_accuracy`](lean/PEPSProofs/TorusGaussianPrefix.lean#L231)
4. [`PEPSProofs.torusPrefixEstimate_probability_reduction`](lean/PEPSProofs/TorusPrefixEstimator.lean#L62)
5. [`PEPSProofs.cavity_product_relative_error_at_radius`](lean/PEPSProofs/Cavity.lean#L184)

## 2. Norm and two responses

[`fd:thm:toruscontours`](lean/MAIN_THEOREMS.md#L66)

1. [`PEPSProofs.FrontierFive.torusContours`](lean/PEPSProofs/TorusContourTheorem.lean#L28)
2. [`PEPSProofs.FrontierFive.torusContour_response_low`](lean/PEPSProofs/TorusContourLow.lean#L25)
3. [`PEPSProofs.gaussianGraph_crossRatio_bound`](lean/PEPSProofs/FiveFullReadout.lean#L21)
4. [`PEPSProofs.log_cross_ratio`](lean/PEPSProofs/Cavity.lean#L38)

## 3. Full torus at D = 5

[`fd:thm:fivefull`](lean/MAIN_THEOREMS.md#L84)

1. [`PEPSProofs.fiveFullTorus`](lean/PEPSProofs/FiveFullTorusTheorem.lean#L86)
2. [`PEPSProofs.fiveFullLocalSectorEstimates`](lean/PEPSProofs/FiveFullTorusTheorem.lean#L81)
3. [`PEPSProofs.FrontierFive.Cut.gaussian_localSectorBounds`](lean/PEPSProofs/FrontierGaussianLocalBounds.lean#L14)

## 4. Low bond dimensions

[`fd:thm:fullfrontier`](lean/MAIN_THEOREMS.md#L104)

1. [`PEPSProofs.FrontierFive.fullFrontier`](lean/PEPSProofs/FullFrontier.lean#L89)
2. [`PEPSProofs.FrontierFive.fullObservables_fixedExteriorDecay`](lean/PEPSProofs/FullObservables.lean#L52)
3. [`PEPSProofs.FrontierFive.fixedExteriorDecay_of_gaussianSectorDecay`](lean/PEPSProofs/FrontierUniformTrace.lean#L191)

## 5. Four simultaneous outputs

[`ext:thm:fullobservables`](lean/MAIN_THEOREMS.md#L116)

1. [`PEPSProofs.FrontierFive.fullObservables`](lean/PEPSProofs/FullObservables.lean#L92)
2. [`PEPSProofs.FrontierFive.fullObservables_of_exteriorDecay`](lean/PEPSProofs/FixedObservableUniformTheorem.lean#L115)
3. [`PEPSProofs.FrontierFive.torusObservables_of_exteriorDecay`](lean/PEPSProofs/FixedObservableUniformTheorem.lean#L31)
4. [`PEPSProofs.FrontierFive.projectedNorm_of_exteriorDecay`](lean/PEPSProofs/FixedObservableUniformProjectedNorm.lean#L48)

## 6. Sparse Born sampling

[`ext:thm:sampler`](lean/MAIN_THEOREMS.md#L133)

1. [`PEPSProofs.ReadoutBorn.bornSparseSampling`](lean/PEPSProofs/BornSparseSampling.lean#L154)
2. [`PEPSProofs.ReadoutBorn.bornSparseSampling_probability`](lean/PEPSProofs/BornSparseSamplingTheorem.lean#L65)
3. [`PEPSProofs.ReadoutBorn.sharpSparseCrossRatioDecay_of_bornTiltCondition`](lean/PEPSProofs/BornSparseSamplingTheorem.lean#L34)
4. [`PEPSProofs.ReadoutBorn.bornDefectCrossRatio_log_le_geometric_rate`](lean/PEPSProofs/BornTiltCrossRatioDecay.lean#L37)
5. [`PEPSProofs.ReadoutBorn.bornDefectCrossRatio_log_of_supportMoments`](lean/PEPSProofs/BornTiltEstimate.lean#L121)
6. [`PEPSProofs.ReadoutBorn.integral_abs_log_le_crossRatio_geometric`](lean/PEPSProofs/BornLogFromCrossRatio.lean#L100)

## 7. Dense bath

[`ext:thm:densebath`](lean/MAIN_THEOREMS.md#L178)

1. [`PEPSProofs.ReadoutBorn.denseBath_countedSampler`](lean/PEPSProofs/DenseBathSamplingTheorem.lean#L23)
2. [`PEPSProofs.ReadoutBorn.countedDenseBathSampler_of_logErrors`](lean/PEPSProofs/DenseBathSampling.lean#L132)
3. [`PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos`](lean/PEPSProofs/BornTiltExterior.lean#L21)

## 8. Fixed and adaptive sampling

[`ext:thm:checkerboardsixqubits`](lean/MAIN_THEOREMS.md#L200)

1. [`PEPSProofs.ReadoutBorn.checkerboard_joint_paper`](lean/StarCertificate/ThroughSeven.lean#L35)
2. [`PEPSProofs.ReadoutBorn.checkerboard_joint_all_parameters`](lean/StarCertificate/ThroughSeven.lean#L22)
3. [`PEPSProofs.ReadoutBorn.checkerboard_joint_seven`](lean/StarCertificate/ThroughSeven.lean#L13)
4. [`PEPSProofs.ReadoutBorn.polygonSeries_seven`](lean/PEPSProofs/CheckerboardSevenPolygonCertificate.lean#L80)

## 9. Constant bias

[`bias:thm:constant`](lean/MAIN_THEOREMS.md#L235)

1. [`PEPSProofs.BiasConstant.fixed_bias`](lean/PEPSProofs/BiasConstantFixed.lean#L16)
2. [`PEPSProofs.BiasConstant.fixed_bias_of_wick_and_size`](lean/PEPSProofs/BiasConstantSupportBounds.lean#L57)
3. [`PEPSProofs.BiasConstant.fixed_bias_of_support_bounds`](lean/PEPSProofs/BiasConstantAlgorithm.lean#L123)
4. [`PEPSProofs.BiasConstant.meanDeletionMoment`](lean/PEPSProofs/BiasConstantMeanInverse.lean#L58)

## 10. Phase cancellation

[`thm:phase`](lean/MAIN_THEOREMS.md#L250)

1. [`PEPSProofs.thmPhase_torus`](lean/PEPSProofs/PhaseGaussian.lean#L347)
2. [`PEPSProofs.phaseGaussian_signTail`](lean/PEPSProofs/PhaseGaussian.lean#L244)
3. [`PEPSProofs.phase_torus_tail_from_moments`](lean/PEPSProofs/Sign.lean#L129)

## 11. Gauges and paired sampling

[`thm:invertiblegrouping`](lean/MAIN_THEOREMS.md#L262)

1. [`PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed_sampling`](lean/PEPSProofs/GaugeGroupingSamplingCertificate.lean#L178)
2. [`PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed`](lean/PEPSProofs/GaugeGroupingSignTheorem.lean#L27)
3. [`PEPSProofs.GaugeGrouping.GaugeReferenceCircuit.torusGaugeRectanglesValid`](lean/PEPSProofs/GaugeGroupingPackedReference.lean#L58)

## 12. Amplitude at fixed powers

[`amp:thm:finitepowers`](lean/MAIN_THEOREMS.md#L308)

1. [`PEPSProofs.AmplitudeFinitePowers.finite_powers`](lean/PEPSProofs/AmplitudeFinitePowersAllOrders.lean#L62)
2. [`PEPSProofs.AmplitudeFinitePowers.finite_powers_limits`](lean/PEPSProofs/AmplitudeFinitePowersPowerLimit.lean#L49)
3. [`PEPSProofs.AmplitudeFinitePowers.PurityMajorant.positive`](lean/PEPSProofs/AmplitudeFinitePowersLinear.lean#L35)
4. [`PEPSProofs.AmplitudeFinitePowers.diamond_volume`](lean/PEPSProofs/AmplitudeFinitePowersVolume.lean#L42)

## 13. Log norm per site

[`thm:striplog`](lean/MAIN_THEOREMS.md#L328)

1. [`PEPSProofs.Circuit.stripArithmetic`](lean/PEPSProofs/CircuitStripArithmetic.lean#L98)
2. [`PEPSProofs.Circuit.stripLogEval`](lean/PEPSProofs/CircuitStrip.lean#L83)
3. [`_private.PEPSProofs.CircuitStrip.0.PEPSProofs.Circuit.strips`](lean/PEPSProofs/CircuitStrip.lean#L68)
4. [`_private.PEPSProofs.CircuitStrip.0.PEPSProofs.Circuit.strip`](lean/PEPSProofs/CircuitStrip.lean#L27)
5. [`PEPSProofs.Circuit.periodic`](lean/PEPSProofs/CircuitTransfer.lean#L78)

## 14. Signed local products

[`thm:signedlocalproducts`](lean/MAIN_THEOREMS.md#L351)

1. [`PEPSProofs.SignedLocalProduct.signed_local_products`](lean/PEPSProofs/SignedLocalProductTheorem.lean#L48)
2. [`PEPSProofs.SignedLocalProduct.native_conclusions_of_rectangle`](lean/PEPSProofs/SignedLocalProductRectangleReduction.lean#L12)
3. [`PEPSProofs.SignedLocalProduct.native_conclusions_of_reference_comparison`](lean/PEPSProofs/SignedLocalProductReferenceReduction.lean#L11)
4. [`PEPSProofs.SignedLocalProduct.native_conclusions_of_packed_comparison`](lean/PEPSProofs/SignedLocalProductPacking.lean#L70)
5. [`PEPSProofs.SignedLocalProduct.native_conclusions_of_tubes`](lean/PEPSProofs/SignedLocalProductReduction.lean#L15)
