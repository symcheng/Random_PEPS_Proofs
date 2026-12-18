import Lean
import PEPSProofs.TorusNativeTheorem
import PEPSProofs.TorusContourTheorem
import PEPSProofs.FiveFullTorusTheorem
import PEPSProofs.FullFrontier
import PEPSProofs.FullObservables
import PEPSProofs.BornSparseSampling
import PEPSProofs.BornSparseTwoTorus
import PEPSProofs.DenseBathFixedProfileTheorem
import PEPSProofs.DenseBathSamplingTheorem
import PEPSProofs.CircuitCapacity
import PEPSProofs.CircuitDensePair
import PEPSProofs.CircuitRotatedSamplers
import PEPSProofs.BiasConstantFixed
import PEPSProofs.CircuitBias
import PEPSProofs.AmplitudeFinitePowersAllOrders
import PEPSProofs.StripLogTheorem
import PEPSProofs.CircuitStripArithmetic
import PEPSProofs.GaugeGroupingSignTheorem
import PEPSProofs.GaugeGroupingGaugeAction
import PEPSProofs.GaugeGroupingSamplingCertificate
import PEPSProofs.GaugeGroupingUnitaryTheorem
import PEPSProofs.SignedLocalProductTheorem
import PEPSProofs.PhaseGaussian
import PEPSProofs.CheckerboardJointComplexity
import PEPSProofs.CheckerboardProfilePrices
import ThroughSeven

open Lean Elab Command

-- The paper form fixes the order of the quantifiers, including the
-- choice of constants before the dimensions of the torus and protocol.
example : PEPSProofs.ReadoutBorn.CheckerboardPaperStatement :=
  PEPSProofs.ReadoutBorn.checkerboard_joint_paper

set_option maxHeartbeats 0 in
run_cmd do
  let entries : Array Name := #[
    ``PEPSProofs.thmA,
    ``PEPSProofs.thmA_regular_torus,
    ``PEPSProofs.Circuit.nativePrefix,
    ``PEPSProofs.Circuit.reject_zero_norm,
    ``PEPSProofs.FrontierFive.torusContours,
    ``PEPSProofs.fiveFullTorus,
    ``PEPSProofs.FrontierFive.fullFrontier,
    ``PEPSProofs.FrontierFive.fullObservables,
    ``PEPSProofs.Circuit.joint,
    ``PEPSProofs.Circuit.Builds.capacity,
    ``PEPSProofs.Circuit.reject_one_gate_pair,
    ``PEPSProofs.Circuit.shared_one_gate_pair,
    ``PEPSProofs.Circuit.reject_zero_shift,
    ``PEPSProofs.ReadoutBorn.bornSparseSampling,
    ``PEPSProofs.ReadoutBorn.bornSparseSampling_smallTorus,
    ``PEPSProofs.ReadoutBorn.bornSparseSampling_empty,
    ``PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript_gaussian_ae,
    ``PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript_gaussian_probability,
    ``PEPSProofs.ReadoutBorn.countedSharpSparseTranscript_cost,
    ``PEPSProofs.ReadoutBorn.countedSharpSparseTranscript_polynomial,
    ``PEPSProofs.ReadoutBorn.countedNativeSmallTorusTranscript_cost_monomial,
    ``PEPSProofs.Circuit.SamplingEval.minimum,
    ``PEPSProofs.Circuit.sparseSampler,
    ``PEPSProofs.Circuit.smallSampler,
    ``PEPSProofs.Circuit.branch_eq,
    ``PEPSProofs.ReadoutBorn.denseBath_fixedProfile_log_decay,
    ``PEPSProofs.ReadoutBorn.denseBath_fixedProfile_theorem,
    ``PEPSProofs.ReadoutBorn.denseBath_countedSampler,
    ``PEPSProofs.Circuit.densePair,
    ``PEPSProofs.Circuit.denseSampler,
    ``PEPSProofs.Circuit.denseBasisSampler,
    ``PEPSProofs.ReadoutBorn.checkerboard_joint_all_parameters,
    ``PEPSProofs.ReadoutBorn.checkerboard_joint_paper,
    ``PEPSProofs.Circuit.checkerSampler,
    ``PEPSProofs.Circuit.checkerBasisSampler,
    ``PEPSProofs.Circuit.adaptiveSampler,
    ``PEPSProofs.BiasConstant.fixed_bias,
    ``PEPSProofs.Circuit.bias,
    ``PEPSProofs.thmPhase,
    ``PEPSProofs.thmPhase_labelled,
    ``PEPSProofs.thmPhase_torus,
    ``PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed,
    ``PEPSProofs.GaugeGrouping.torusGaugeGrouping_growing,
    ``PEPSProofs.GaugeGrouping.torusLargeSignEvent_eq_sSup,
    ``PEPSProofs.GaugeGrouping.isOpen_torusLargeSignEvent,
    ``PEPSProofs.GaugeGrouping.torusPairedIdeal_success_bounds,
    ``PEPSProofs.GaugeGrouping.torusPairedIdeal_success_le_exp,
    ``PEPSProofs.GaugeGrouping.torusPairedImportanceSample_conditionalMean,
    ``PEPSProofs.GaugeGrouping.torusAdaptiveSampling_relativeMSE,
    ``PEPSProofs.GaugeGrouping.torusGaugeNormSq_ae_pos,
    ``PEPSProofs.GaugeGrouping.nativeGaugeTensor_stateCoeff,
    ``PEPSProofs.GaugeGrouping.nativeGaugeAmplitude_eq_literal,
    ``PEPSProofs.GaugeGrouping.torusRealGroupedSign_eq_paired,
    ``PEPSProofs.GaugeGrouping.torusRealGroupedSign_pos,
    ``PEPSProofs.GaugeGrouping.torusPairedEstimate_mean_variance,
    ``PEPSProofs.GaugeGrouping.torusPaired_relative_variance,
    ``PEPSProofs.GaugeGrouping.torusPairedIdeal_exists,
    ``PEPSProofs.GaugeGrouping.measurableSet_torusGaugeSamplingEvent,
    ``PEPSProofs.GaugeGrouping.torusGaugeSamplingEvent_measure,
    ``PEPSProofs.GaugeGrouping.torusAdaptiveSampling_relativeMSE_exp,
    ``PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed_sampling,
    ``PEPSProofs.AmplitudeFinitePowers.finite_powers,
    ``PEPSProofs.StripLog.stripLog,
    ``PEPSProofs.Circuit.stripLogEval,
    ``PEPSProofs.Circuit.stripArithmetic,
    ``PEPSProofs.SignedLocalProduct.signed_local_products]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in entries do
    let decl ← getConstInfo n
    unless decl matches .thmInfo _ do throwError m!"Not a theorem {n}"
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a ↦ allowed.contains a) do
      throwError m!"Nonstandard axioms {n} {axioms}"
    logInfo m!"Axioms\t{n}\t{axioms}"
    logInfo m!"Statement {n}\n{decl.type}\nEndStatement"
    for dep in decl.getUsedConstantsAsSet do
      if (`PEPSProofs).isPrefixOf dep || (`_private.PEPSProofs).isPrefixOf dep then
        let info ← getConstInfo dep
        let kind := if info matches .thmInfo _ then "theorem" else "constant"
        logInfo m!"Edge\t{n}\t{dep}\t{kind}"
  logInfo m!"Checked {entries.size} main-text declarations"

#print PEPSProofs.ReadoutBorn.CheckerboardPaperStatement
#print PEPSProofs.ReadoutBorn.CheckerboardPaperAt
