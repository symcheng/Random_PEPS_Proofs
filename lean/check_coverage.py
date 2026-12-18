"""Audit the manually reviewed theorem map against the release index and Lean.

Run with python3 -B check_coverage.py after building the imported modules.
The correspondence with each mathematical statement is reviewed in MAIN_THEOREMS.md.
Only StarCertificate/verify.py --through-seven --audit-coverage can add the
checkerboard theorem and the two appendix specializations, using that run's modules.
"""

import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
INDEX = HERE / 'theorem_index.tsv'

BASELINE_TARGETS = (
    'PEPSProofs.TorusNativeTheorem',
    'PEPSProofs.TorusContourTheorem',
    'PEPSProofs.FiveFullTorusTheorem',
    'PEPSProofs.FullFrontier',
    'PEPSProofs.FullObservables',
    'PEPSProofs.BornSparseSampling',
    'PEPSProofs.BornSparseTwoTorus',
    'PEPSProofs.DenseBathFixedProfileTheorem',
    'PEPSProofs.DenseBathSamplingTheorem',
    'PEPSProofs.CircuitCapacity',
    'PEPSProofs.CircuitDensePair',
    'PEPSProofs.CircuitRotatedSamplers',
    'PEPSProofs.BiasConstantFixed',
    'PEPSProofs.CircuitBias',
    'PEPSProofs.AmplitudeFinitePowersAllOrders',
    'PEPSProofs.StripLogTheorem',
    'PEPSProofs.CircuitStripArithmetic',
    'PEPSProofs.GaugeGroupingSignTheorem',
    'PEPSProofs.GaugeGroupingGaugeAction',
    'PEPSProofs.GaugeGroupingSamplingCertificate',
    'PEPSProofs.GaugeGroupingUnitaryTheorem',
    'PEPSProofs.SignedLocalProductTheorem',
    'PEPSProofs.PhaseGaussian',
)

CHECKERBOARD_LABEL = 'ext:thm:checkerboardsixqubits'
CHECKERBOARD_DECLARATIONS = ('ReadoutBorn.checkerboard_joint_all_parameters',
                            'ReadoutBorn.checkerboard_joint_paper',
                            'Circuit.checkerSampler',
                            'Circuit.checkerBasisSampler',
                            'Circuit.adaptiveSampler')

# All listed declarations are required for the label. Names are relative to PEPSProofs.
REVIEWED = {
    'thm:A': ('thmA', 'thmA_regular_torus', 'Circuit.nativePrefix', 'Circuit.reject_zero_norm'),
    'fd:thm:toruscontours': ('FrontierFive.torusContours',),
    'fd:thm:fivefull': ('fiveFullTorus',),
    'fd:thm:fullfrontier': ('FrontierFive.fullFrontier',),
    'ext:thm:fullobservables': ('FrontierFive.fullObservables', 'Circuit.joint',
                                'Circuit.Builds.capacity', 'Circuit.reject_one_gate_pair',
                                'Circuit.shared_one_gate_pair', 'Circuit.reject_zero_shift'),
    'ext:thm:sampler': ('ReadoutBorn.bornSparseSampling', 'ReadoutBorn.bornSparseSampling_smallTorus',
                        'ReadoutBorn.bornSparseSampling_empty',
                        'ReadoutBorn.countedNativeSmallTorusTranscript_gaussian_ae',
                        'ReadoutBorn.countedNativeSmallTorusTranscript_gaussian_probability',
                        'ReadoutBorn.countedSharpSparseTranscript_cost',
                        'ReadoutBorn.countedSharpSparseTranscript_polynomial',
                        'ReadoutBorn.countedNativeSmallTorusTranscript_cost_monomial',
                        'Circuit.SamplingEval.minimum',
                        'Circuit.sparseSampler', 'Circuit.smallSampler', 'Circuit.branch_eq'),
    'ext:thm:densebath': ('ReadoutBorn.denseBath_fixedProfile_log_decay',
                          'ReadoutBorn.denseBath_fixedProfile_theorem', 'ReadoutBorn.denseBath_countedSampler',
                          'Circuit.densePair', 'Circuit.denseSampler', 'Circuit.denseBasisSampler'),
    'bias:thm:constant': ('BiasConstant.fixed_bias', 'Circuit.bias'),
    'thm:phase': ('thmPhase', 'thmPhase_labelled', 'thmPhase_torus'),
    'thm:invertiblegrouping': (
        'GaugeGrouping.torusGaugeGrouping_fixed',
        'GaugeGrouping.torusGaugeGrouping_growing',
        'GaugeGrouping.torusLargeSignEvent_eq_sSup',
        'GaugeGrouping.isOpen_torusLargeSignEvent',
        'GaugeGrouping.torusPairedIdeal_success_bounds',
        'GaugeGrouping.torusPairedIdeal_success_le_exp',
        'GaugeGrouping.torusPairedImportanceSample_conditionalMean',
        'GaugeGrouping.torusAdaptiveSampling_relativeMSE',
        'GaugeGrouping.torusGaugeNormSq_ae_pos',
        'GaugeGrouping.nativeGaugeTensor_stateCoeff',
        'GaugeGrouping.nativeGaugeAmplitude_eq_literal',
        'GaugeGrouping.torusRealGroupedSign_eq_paired',
        'GaugeGrouping.torusRealGroupedSign_pos',
        'GaugeGrouping.torusPairedEstimate_mean_variance',
        'GaugeGrouping.torusPaired_relative_variance',
        'GaugeGrouping.torusPairedIdeal_exists',
        'GaugeGrouping.measurableSet_torusGaugeSamplingEvent',
        'GaugeGrouping.torusGaugeSamplingEvent_measure',
        'GaugeGrouping.torusAdaptiveSampling_relativeMSE_exp',
        'GaugeGrouping.torusGaugeGrouping_fixed_sampling',
    ),
    'amp:thm:finitepowers': ('AmplitudeFinitePowers.finite_powers',),
    'thm:striplog': ('StripLog.stripLog', 'Circuit.stripLogEval', 'Circuit.stripArithmetic'),
    'thm:signedlocalproducts': ('SignedLocalProduct.signed_local_products',),
    'thm:gaugegrouping': ('GaugeGrouping.torusUnitaryGrouping_fixed', 'GaugeGrouping.torusUnitaryGrouping_growing'),
}


def theorem_ranges(source):
    """Read labels and line numbers only, in the order of the reviewed reference."""
    rows = source.splitlines()
    if not rows or rows[0] != 'section\tlabel\tfirst\tlast':
        raise ValueError('Invalid theorem index header')
    main, appendix = {}, {}
    previous = 0
    for i, row in enumerate(rows[1:], 1):
        match = re.fullmatch(r'(main|appendix)\t([A-Za-z0-9:-]+)\t([1-9][0-9]*)\t([1-9][0-9]*)', row)
        if not match:
            raise ValueError(f'Invalid theorem index row {i}')
        section, key, first, last = match.groups()
        if section != ('main' if i <= 14 else 'appendix') or key in main or key in appendix:
            raise ValueError(f'Misplaced section or duplicate theorem label: {key}')
        if not previous < int(first) <= int(last):
            raise ValueError(f'Invalid or overlapping theorem range: {key}')
        target = main if section == 'main' else appendix
        target[key] = (int(first), int(last))
        previous = int(last)
    if len(main) != 14 or len(appendix) != 36:
        raise ValueError('Expected 14 main and 36 supplemental theorem labels')
    missing = REVIEWED.keys() - main.keys() - appendix.keys()
    if missing:
        raise ValueError(f'Reviewed labels absent from index: {sorted(missing)}')
    return main, appendix


def theorem_labels():
    main, appendix = theorem_ranges(INDEX.read_text(encoding='utf-8'))
    return list(main), list(appendix)


def check_prerequisites(star_targets=()):
    """Ask Lake to reject stale or missing project objects, without rebuilding."""
    targets = (*BASELINE_TARGETS, *star_targets)
    status = subprocess.run(['lake', '--no-build', 'build', *targets], cwd=HERE,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if status.returncode:
        raise SystemExit('\n'.join(status.stdout.splitlines()[-10:]) +
                         '\n请先在 Lean 项目目录构建对应模块。\nlake build ' + ' '.join(targets))


# The residual groups before merging the star, scaled and binary branches.
# The Lean comparison below ties these exclusive cutoffs to the actual profile.
PROFILE_LIMITS = (70, 23, 12, 7, 5, 4, 3)


def parameter_cases():
    upper = [(d, p) for d, limit in enumerate(PROFILE_LIMITS, 6) for p in range(3, limit)]
    return [*upper, (7, 2), (8, 2)]


def parameter_audit():
    """Specialize the paper statement without fixing the constants, side length or protocol."""
    cases = parameter_cases()
    if len(cases) != 105 or len(set(cases)) != 105:
        raise ValueError('Expected 105 distinct residual parameter pairs')
    proofs = '\n'.join(
        f'theorem case_{d}_{p} : AppendixReuse.Sampling {d} {p} (by decide) :=\n'
        f'  checkerboard_joint_paper {d} {p} (by decide) (by decide)'
        for d, p in cases)
    entries = ',\n      '.join(f'``case_{d}_{p}' for d, p in cases)
    return f"""
namespace PEPSProofs.ReadoutBorn.ParameterAudit

example : [6, 7, 8, 9, 10, 11, 12].map CheckerboardProfile.rows = {list(PROFILE_LIMITS)} := by
  decide +kernel

{proofs}

open Lean Elab Command in
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let instanceNames := [
      {entries}]
  unless instanceNames.length == 105 do throwError "Incomplete checkerboard case list"
  for name in instanceNames do
    let decl ← getConstInfo name
    unless decl matches .thmInfo _ do throwError m!"Expected a theorem {{name}}"
    unless decl.getUsedConstantsAsSet.contains ``checkerboard_joint_paper do
      throwError m!"{{name}} did not use the paper entry"
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun n ↦ standard.contains n) do
      throwError m!"Unexpected axioms for {{name}} in {{axioms}}"
    logInfo m!"{{name}} depends on axioms {{axioms}}"
  logInfo "Checked 105 distinct checkerboard paper instances"

end PEPSProofs.ReadoutBorn.ParameterAudit
"""


# The other two consequences in AppendixReuseAudit cover sampling clauses only.
APPENDIX_REUSE = {
    'ext:thm:checkerboardseven': ('AppendixReuse.checkerboardSeven',),
    'amp:thm:edgecorrect': ('AppendixReuse.edgeCorrect',),
}


def audit(*, no_lean_memory_limit=False, certificate_env=None):
    """Check all entries together. Only the live star verifier supplies an environment."""
    main, appendix = theorem_labels()
    reviewed = REVIEWED
    source = 'import Lean\n' + ''.join(f'import {target}\n' for target in BASELINE_TARGETS)
    if certificate_env is None:
        check_prerequisites()
        command = ['lake', 'env', 'lean']
    else:
        if CHECKERBOARD_LABEL not in main:
            raise ValueError(f'Missing main theorem: {CHECKERBOARD_LABEL}')
        missing = APPENDIX_REUSE.keys() - set(appendix)
        if missing:
            raise ValueError(f'Missing appendix theorems: {sorted(missing)}')
        reviewed = {**REVIEWED, CHECKERBOARD_LABEL: CHECKERBOARD_DECLARATIONS, **APPENDIX_REUSE}
        source += 'import PEPSProofs.CheckerboardJointComplexity\nimport PEPSProofs.CheckerboardProfilePrices\n'
        # Elaborate the specializations and their dependency checks in this same Lean process.
        source += (HERE / 'AppendixReuseAudit.lean').read_text(encoding='utf-8')
        source += """
example : PEPSProofs.ReadoutBorn.CheckerboardPaperStatement :=
  PEPSProofs.ReadoutBorn.checkerboard_joint_paper
"""
        source += parameter_audit()
        # Keep the absolute, temporary-directory-first LEAN_PATH from compilation.
        command = ['lean']
    if any(not names for names in reviewed.values()):
        raise ValueError('A reviewed theorem must have at least one Lean declaration')
    names = sorted({name for group in reviewed.values() for name in group})
    quoted = ',\n      '.join('``PEPSProofs.' + name for name in names)
    source += """

open Lean Elab Command in
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      """ + quoted + """] do
    unless (← getConstInfo name) matches .thmInfo _ do
      throwError m!"{name} is not a theorem"
    let extra := (← Lean.collectAxioms name).filter (fun a ↦ !standard.contains a)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"
  logInfo "Coverage audit passed"
"""
    memory = [] if no_lean_memory_limit else ['-M', '12288']
    result = subprocess.run([*command, '-j', '2', *memory, '-s', '65536',
                             '-DwarningAsError=true', '-DrelaxedAutoImplicit=false', '--stdin'],
                            cwd=HERE, env=certificate_env, input=source, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or 'Coverage audit passed' not in result.stdout.splitlines():
        raise SystemExit('Lean did not confirm the coverage audit.\n' + result.stdout)
    if certificate_env is not None:
        cases = 'Checked 105 distinct checkerboard paper instances'
        reuse = 'Checked appendix reuse: two full theorems and two sampling clauses'
        if cases not in result.stdout.splitlines():
            raise SystemExit('Lean did not confirm all checkerboard cases.\n' + result.stdout)
        if reuse not in result.stdout.splitlines():
            raise SystemExit('Lean did not confirm the appendix dependencies.\n' + result.stdout)
        print(cases)
        print(reuse)
    return reviewed, main, appendix, len(names)


def print_report(reviewed, main, appendix, count):
    print(f'通过传递公理审计的 Lean 定理入口共 {count} 个。')
    for title, labels in [('正文', main), ('附录', appendix)]:
        report(title, labels, reviewed)
        for label in labels:
            if label in reviewed:
                print(f'  {label}  →  {", ".join(reviewed[label])}')
            elif labels is main:
                print(f'  {label}  未完整覆盖')
    report('全文', main + appendix, reviewed)


def report(title, labels, reviewed):
    count = sum(key in reviewed for key in labels)
    print(f'{title}  {count}/{len(labels)}  ({count / len(labels):.1%})')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-lean-memory-limit', action='store_true',
                        help='Omit the local Lean memory limit for a server audit.')
    args = parser.parse_args()
    print_report(*audit(no_lean_memory_limit=args.no_lean_memory_limit))
