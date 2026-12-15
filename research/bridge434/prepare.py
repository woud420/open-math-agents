"""Reproduce the Lean sources needed to use the WeakPNT proof with Lean v4.34.1."""

import argparse
from hashlib import sha256
from pathlib import Path


HASHES = {
    'Analysis/Distribution/SchwartzSpace/CompactSupport':
        'da20ec04c88296d572e12ec8eccd8341ec0965b6b1af5a61162045842fe83fea',
    'NumberTheory/LSeries/WienerIkehara':
        '9b9ca1808e4ade0b5f451a28e97c0bb1eb633f0248c32294cb265b51d642fe61',
    'NumberTheory/LSeries/WeakPNT':
        'bd640757904ef7308aec299b7f54f145f51d23b35d5226c200063a108767da1f',
    'NumberTheory/Chebyshev':
        'd3a4521dc9c5bcf1b557028b9f25ba39251dfc364339bbddf98461f614d9b7f9',
}


def upstream(path, module):
    file = path / 'Mathlib' / (module + '.lean')
    content = file.read_bytes()
    if sha256(content).hexdigest() != HASHES[module]:
        raise SystemExit(f'{file} does not match Mathlib v4.36.0')
    return content.decode()


def patches(s, *changes):
    for a, b in changes:
        if a not in s:
            raise SystemExit(f'Cannot locate {a!r} in source')
        s = s.replace(a, b)
    return s


def backport(mathlib):
    if (mathlib / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.36.0':
        raise SystemExit('Please supply a local Mathlib v4.36.0 source tree')
    def read(m):
        return upstream(mathlib, m)

    yield 'BridgeCompact', read('Analysis/Distribution/SchwartzSpace/CompactSupport')
    ch = read('NumberTheory/Chebyshev').splitlines()
    text = '\n'.join([
        *ch[:9],
        'public import Mathlib.NumberTheory.Chebyshev',
        'import Mathlib.Algebra.Order.Floor.Semifield',
        '',
        '-- Five estimates used by WeakPNT, ported from Mathlib 4.36 Chebyshev.lean.',
        *ch[58:66], *ch[499:505], *ch[653:673],
        'open Asymptotics Filter MeasureTheory',
        *ch[922:950],
        'end Chebyshev'
    ])
    yield 'BridgeChebyshev', patches(text, (
        'isLittleO_id_iff_tendsto (by simp)', 'isLittleO_iff_tendsto (by simp)'))
    yield 'BridgeIkehara', patches(read('NumberTheory/LSeries/WienerIkehara'),
        ('import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport',
         'import BridgeCompact'),
        ('namespace WienerIkehara', """namespace WienerIkehara

-- Adapted from Mathlib 4.36, Analysis/SpecialFunctions/ImproperIntegrals.lean
-- by David Loeffler and Analysis/Fourier/Notation.lean by Moritz Doll under Apache 2.0.
private lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

private theorem fourier_sub (f g : 𝓢(ℝ, ℂ)) : 𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (AddMonoidHom.mk' 𝓕 fourier_add) f g"""),
        ('      fun_prop (disch := simp [hn])', """      exact (continuous_const.div
        (Complex.continuous_ofReal.const_cpow (Or.inl (by exact_mod_cast hn)))
        (fun _ => fun h => (show (n : ℂ) ≠ 0 by exact_mod_cast hn) ((Complex.cpow_eq_zero_iff _ _).mp h).1)).mul
          continuous_const"""),
        ('(fun _ ↦ (h2 (mem_range_self x)).2) (by grind)',
         '(fun _ ↦ (h2 (mem_range_self x)).2) (fun hx => le_of_eq (notMem_support.1 (by rwa [h3])))'))
    yield 'BridgeWeakPNT', patches(read('NumberTheory/LSeries/WeakPNT'),
        ('public import Mathlib.NumberTheory.LSeries.WienerIkehara', 'public import BridgeIkehara'),
        ('public import Mathlib.NumberTheory.Chebyshev', 'public import BridgeChebyshev'))


def growth(sources):
    pending = ['A211384BoxColorGrowth', 'A211384TightProduct',
               'A211384ShiftMargin', 'A211384BoxHalfBound', 'A211384BoxCubic', 'A211384ABCPairs',
               'A211384BoxChain', 'A211384BoxPellBase', 'A211384ABCPellChain',
               'A211384ABCPellFive', 'A211384ABCPellConclusion', 'A211384BoxDepressed',
               'A211384ABCPellGapConclusion', 'A211384SixthRays', 'A211384SixthShiftResidue',
               'A211384SixthPredecessor', 'A211384SixthRawLoss',
               'A211384SixthPowerGap', 'A211384ABCPellGapModulus', 'A211384ABCPellCriticalPair',
               'A211384SixthRelative', 'A211384ABCPellTinyPair',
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
               'A211384ABCUpperFactors', 'A211384ABCPellUpperCount', 'A211384ABCRepeatedOld',
               'A211384ABCPellUpperSeparation', 'A211384ABCFourthElim',
               'A211384ABCDiagonalRatio', 'A211384ABCUpperScale',
               'A211384ABCDiagonalGap', 'A211384ABCOuterProduct',
               'A211384ABCPellUpperCube',
               'A211384ABCRadPair']
    done = set()
    while pending:
        m = pending.pop()
        if m in done:
            continue
        done.add(m)
        s = (sources / (m + '.lean')).read_text()
        s = s.replace('Mathlib.NumberTheory.LSeries.WeakPNT', 'BridgeWeakPNT')
        if m == 'A211384Super':
            # Use the sequence definitions already in the ABC proof.
            s = s[:s.index('/-!\n# Consecutive terms')] + s[s.index('open Filter Finset'):]
            s = patches(s, ('Standalone file for Lean and Mathlib v4.36.0.',
                            'Ported to Lean and Mathlib v4.34.1 using A211384ABCSequence.'),
                        ('import BridgeWeakPNT', 'import BridgeWeakPNT\nimport A211384ABCSequence'))
            s = s.replace('| ind ', '| h ')
        if m == 'A211384BoxUpper':
            s = patches(s, ('| ind n ih =>', '| h n ih =>'))
        pending.extend(line.split()[1] for line in s.splitlines()
                       if line.startswith('import A211384')
                       and not line.startswith(('import A211384ABC', 'import A211384Bridge', 'import A211384Low')))
        yield m, s


def low(sources):
    s = patches((sources / 'A211384SquareInterval.lean').read_text(),
        ('import A211384Descent', """import A211384ABCSequence

namespace A211384Prefix
open OMA.S_oeis_a211384
theorem increasing : StrictMono a := A211384ABC.increasing
end A211384Prefix

namespace A211384Research
open OMA.S_oeis_a211384
theorem positive (n : ℕ) (hn : 0 < n) : 0 < a n := A211384ABC.pos n hn
def modulus (n : ℕ) := n.properDivisors.lcm a
end A211384Research"""),
        ('a (p^2) = a (p^2-1)+1 ↔ a p ∣ T-1 := by',
         'a (p^2) = a (p^2-1)+1 → a p ∣ T-1 := by'))
    # Only the forward implication is needed by the low-multiplicity argument.
    s = s[:s.index('  have h₀ : 3 ≤ p^2')] + """  intro hu
  have hv : a p ∣ a (p^2) := term_dvd (by rw [sq]; exact dvd_mul_right ..)
  rw [hu,hw,add_assoc,Nat.dvd_add_right (term_dvd (dvd_mul_right p (p-1)))] at hv
  exact (Nat.dvd_add_right hv).mp (by rw [hm]; exact dvd_mul_right ..)

""" + s[s.index('theorem decomposition'):s.index('theorem dichotomy')]
    yield 'BridgeFoundations', patches(s, ('(criterion hp hp3 hT hw).mp hu',
                                            'criterion hp hp3 hT hw hu')) + 'end A211384SquareInterval'
    modules = 'Half Mass Maximal Exact Trichotomy Sieve Tail Prefix Intersection Fresh Prime Many Event'
    for name in modules.split():
        m = 'A211384Low' + name
        s = (sources / (m + '.lean')).read_text()
        s = s.replace('import A211384FreeResidue', 'import BridgeFoundations')
        if name == 'Mass':
            s = patches(s, ('rcases hr.dvd_lcm.mp h',
                            'rcases hr.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _))'))
        if name == 'Exact':
            s = s.replace('if_neg ', 'ite_eq_right ')
        if name == 'Intersection':
            s = patches(s, ('Finset.lcm_dvd_prod I f',
                            'Finset.lcm_dvd (fun _ hi => Finset.dvd_prod_of_mem f hi)'))
        if name == 'Prime':
            s = patches(s, ('import A211384LowFresh',
                            'import A211384LowFresh\nimport Mathlib.NumberTheory.Primorial'))
        yield m, s


SCALE_BLOCKS = [
    ("Step", "def Bad", "def Earlier"),
    ("Even", "def mult", "theorem mult_lower"),
    ("Missing", "def missing", "theorem missing_pos"),
    ("CrossLift", "theorem cross_lift", "#print"),
    ("MixedStep", "theorem quotient_floor", "#print"),
    ("MixedChain", "def surplus", "#print"),
    ("MixedPerm", "theorem lower_split", "#print"),
    ("MixedDescent", "theorem short_product", "theorem mixed_descent"),
    ("MixedPrimes", "def pack", "theorem primeLinks_pair"),
    ("MixedSplit", "theorem primeLinks_split", "#print"),
    ("MixedJump", "theorem Tight.prime", "theorem Tight.jump"),
]


def scale_minimal(sources):
    """Share the existing greedy proofs with the analytic estimates."""
    yield """import A211384ABCSequence
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000
"""
    for suffix, start, end in SCALE_BLOCKS:
        source = (sources / f"A211384Greedy{suffix}.lean").read_text()
        first = source.index(start)
        yield source[first : source.index(end, first)]
    yield "end A211384Greedy\n"


def fall_minimal(sources):
    """Port just the recurrence facts needed for the end of a doubling interval."""
    yield '''import A211384ScaleMinimal
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000
'''
    for suffix, start, end in [
            ('Step', 'def M (', 'theorem earlier_even'),
            ('Even', 'theorem mult_lower', 'theorem half_gap'),
            ('Spacing', 'theorem modulus_dvd', 'theorem modulus_pos'),
            ('Three', 'theorem three_not_prime_term', 'theorem three_test')]:
        text = (sources / f'A211384Greedy{suffix}.lean').read_text()
        first = text.index(start)
        yield text[first:text.index(end, first)]
    yield 'end A211384Greedy\n'


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, default=here.parent / 'mathlib436')
    parser.add_argument('--sources', type=Path, default=here.parent)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--check', action='store_true', help='Check the generated sources without writing')
    args = parser.parse_args()
    modules = dict(backport(args.mathlib))
    modules.update(growth(args.sources))
    modules.update(low(args.sources))
    modules['A211384ScaleMinimal'] = ''.join(scale_minimal(args.sources))
    modules['A211384ScaleRecurrence'] = ''.join(fall_minimal(args.sources))
    prev = 'A211384ScaleRecurrence'
    for suffix in ('Climb', 'Entry', 'Fall'):
        name = 'A211384Prong' + suffix
        text = (args.sources / (name + '.lean')).read_text()
        modules[name] = 'import ' + prev + '\n' + text.split('\n', 1)[1]
        prev = name
    for suffix in ('Gap', 'Tight', 'Rough', 'Count', 'Opposite', 'Fall', 'Origin',
                   'Packing', 'Cofactor', 'Prongs', 'ProngGrowth',
                   'Short', 'ShortGap', 'Mass', 'Steps', 'Flat', 'Weighted',
                   'Twin', 'Global', 'Reciprocal', 'GlobalGap', 'Dilate', 'Quantified',
                   'Local', 'Blocks', 'Pointwise', 'Spike', 'Windows', 'Witness', 'PrimeStep', 'Descent'):
        name = 'A211384Scale' + suffix
        modules[name] = (args.sources / (name + '.lean')).read_text()
    for suffix in ('Square', 'Scaled', 'Cube', 'Split', 'Twist', 'Gap', 'Count', 'Interval',
                   'Error', 'Auxiliary', 'Depressed', 'Norm'):
        name = 'A211384Sixth' + suffix
        text = (args.sources / (name + '.lean')).read_text()
        if suffix == 'Interval':
            text = 'import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas\n' + text
        modules[name] = text.replace('import Mathlib\n', 'import Mathlib.Tactic\n')
    for suffix in ('', 'Prune', 'Short', 'Discrepancy', 'Zero', 'Shift', 'Window', 'Last',
                   'Exceptions', 'Ratio', 'Source', 'Relations', 'Cubic', 'Early',
                   'Bilateral', 'Shifts', 'Record', 'Separate', 'Shared', 'Crossed', 'Paired',
                   'Denominator', 'Linear', 'DenomAvoid', 'HalfSize', 'Half', 'PrimeHalf',
                   'CubeHalf', 'CubeDivisor', 'CubeIncrement', 'SquareHalf',
                   'SquareSize', 'SquarePower', 'SquareGap', 'SquareCommon',
                   'UpperPower', 'UpperNext', 'UpperCube',
                   'Cover', 'PowerHalf', 'PowerTwist',
                   'NonexactBound', 'Nonexact', 'NonexactSize', 'NonexactHalf',
                   'FourthDiscriminant', 'FourthGap', 'FourthRemainder', 'FourthCarry',
                   'FourthSize', 'FourthBound', 'FourthHalf', 'FreshQuadratic', 'FreshBound',
                   'GcdQuadratic', 'GcdBound', 'GcdAvoid', 'GcdLarge', 'GcdFine', 'GcdHalf'):
        name = 'A211384Bridge' + suffix
        modules[name] = (here / (name + '.lean')).read_text()
    # Recheck the abc modules in the same output tree, sharing one definition of a.
    pending = list(modules)
    while pending:
        m = pending.pop()
        for line in modules[m].splitlines():
            if line.startswith('import A211384ABC'):
                dep = line.split()[1]
                if dep not in modules:
                    modules[dep] = (args.sources / (dep + '.lean')).read_text()
                    pending.append(dep)
    bad = []
    for m, text in modules.items():
        f = args.output / (m + '.lean')
        data = (text.rstrip() + '\n').encode()
        if f.exists():
            if f.read_bytes() != data:
                bad.append(f)
        elif args.check:
            bad.append(f)
        else:
            f.parent.mkdir(exist_ok=True, parents=True)
            with f.open('xb') as dest:
                dest.write(data)
    if bad:
        raise SystemExit('Missing or different files:\n' + '\n'.join(map(str, bad)))
    print(f'{len(modules)} generated Lean modules verified in {args.output}')


if __name__ == '__main__':
    main()
