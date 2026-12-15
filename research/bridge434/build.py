"""Check the generated Lean 4.34.1 sources in an existing OpenAI Math Lake environment."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess


def dependencies(directory, targets):
    pending = list(targets)
    deps = {}
    while pending:
        m = pending.pop()
        if m in deps:
            continue
        file = directory / (m + '.lean')
        if not file.is_file():
            raise SystemExit(f'Missing {file}. Run prepare.py first.')
        deps[m] = []
        for line in file.read_text().splitlines():
            if line.startswith(('public import ', 'import ')):
                child = line.split()[-1]
                if (directory / (child + '.lean')).is_file():
                    deps[m].append(child)
        pending.extend(deps[m])
    return deps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('targets', nargs='*', default=['A211384BridgeCubic',
                        'A211384BridgeSource', 'A211384SixthNorm',
                        'A211384ScaleCount', 'A211384ScaleOpposite', 'A211384ScaleOrigin',
                        'A211384ScaleDescent',
                        'A211384ScaleTwin', 'A211384ScaleQuantified',
                        'A211384ScaleShortGap', 'A211384ScaleWeighted',
                        'A211384ScalePacking', 'A211384ScaleProngGrowth',
                        'A211384ABCPairs', 'A211384BoxHalfBound',
                        'A211384ABCPellChain', 'A211384ABCPellFive',
                        'A211384BridgeEarly', 'A211384ABCPellConclusion',
                        'A211384ABCPellGapConclusion', 'A211384SixthPredecessor',
                        'A211384BridgeRecord', 'A211384BridgeShifts',
                        'A211384SixthRawLoss', 'A211384BridgeSeparate',
                        'A211384ABCPellGapModulus', 'A211384ABCPellCriticalPair',
                        'A211384BridgeSquarePower', 'A211384ABCPellTinyPair',
                        'A211384ABCPellTinyGap', 'A211384ABCPellSlope',
                        'A211384ABCFineScale', 'A211384ABCHessian',
                        'A211384ABCCubicSplit', 'A211384ABCSixthRad',
                        'A211384ABCDivisorInterval',
                        'A211384CompositeBefore', 'A211384CompositeSmallNext',
                        'A211384WidePrimeEight', 'A211384WidePrimeLcm',
                        'A211384CompositeCrossPair',
                        'A211384CompositeNinthJump',
                        'A211384WideJointBudget', 'A211384WidePrimeBandTail',
                        'A211384CompositeStrong',
                        'A211384ABCPhiResidue', 'A211384CompositeTwice',
                        'A211384CompositeOptions', 'A211384WideArcResult', 'A211384WideArcOffset', 'A211384WideArcLift',
                        'A211384ABCArcOrder', 'A211384CompositeMixed',
                        'A211384ABCEvenGap',
                        'A211384WideStaggerWidth',
                        'A211384CompositeImproved', 'A211384WideLinearPower',
                        'A211384ABCExponentStep',
                        'A211384CompositeMass', 'A211384WideLocal',
                        'A211384ABCCommonSize', 'A211384WideBand',
                        'A211384WideOdd',
                        'A211384CompositePower', 'A211384CompositeWindow',
                        'A211384ABCCubeRange',
                        'A211384ABCUpperFactors', 'A211384ABCPellUpperCount',
                        'A211384ABCRepeatedOld',
                        'A211384ABCPellUpperSeparation', 'A211384ABCFourthElim',
                        'A211384BridgeFourthHalf',
                        'A211384ABCDiagonalRatio', 'A211384ABCUpperScale',
                        'A211384ABCDiagonalGap', 'A211384ABCOuterProduct',
                        'A211384ABCPellUpperCube',
                        'A211384ABCRadPair', 'A211384BridgeSquareCommon',
                        'A211384BridgeUpperCube', 'A211384BridgePowerTwist',
                        'A211384BridgeNonexactHalf', 'A211384BridgeFreshBound',
                        'A211384BridgeGcdHalf', 'A211384SixthRelative'])
    args = parser.parse_args()
    directory = args.output.resolve()
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if not version.startswith('Lean (version 4.34.1,'):
        raise SystemExit(f'Expected Lean v4.34.1, got {version}')
    deps = dependencies(directory, args.targets)
    if any(directory.glob('*.olean')):
        raise SystemExit('Please prepare a fresh output directory for this build.')
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(filter(None, [str(directory), env.get('LEAN_PATH')]))

    def check(m):
        f = directory / (m + '.lean')
        with f.with_suffix('.log').open('w') as log:
            result = subprocess.run(['lean', '--root=' + str(directory), '-j1',
                                     '-o', f.with_suffix('.olean'), f],
                                    env=env, stdout=log, stderr=subprocess.STDOUT)
        msg = f.with_suffix('.log').read_text()
        if msg:
            print(msg, end='', flush=True)
        if result.returncode:
            raise SystemExit(f'Failed to check {f}')
        print(f'Checked {m}', flush=True)

    graph = TopologicalSorter(deps)
    graph.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = {}
        while graph.is_active():
            for m in graph.get_ready():
                pending[pool.submit(check, m)] = m
            first = next(as_completed(pending))
            first.result()
            graph.done(pending.pop(first))
    print(f'Checked {len(deps)} Lean modules in {directory}')


if __name__ == '__main__':
    main()
