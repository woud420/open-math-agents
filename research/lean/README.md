# Lean research proofs

The standalone proofs in `Research/` use Lean 4.33.1 and Mathlib. The manifest pins the dependency revisions.

```sh
lake exe cache get
lake build
```

To see one file’s kernel axiom reports directly, run `lake env lean Research/JohnEllipsoidSlices.lean`.

## Proofs by problem

| Problem | Lean results |
| --- | --- |
| Decimal fives in powers of three (A131617) | [Sparse exponents](Research/SparseExponentFives.lean), [exact suffix counts](Research/PowerDigitDensity.lean), [digit-frequency bounds on arbitrary intervals](Research/FullFiveFrequency.lean), and [recurring runs with explicit periods](Research/EffectiveFiveRuns.lean). |
| Prime values of `n * (p^n - 1) + 1` (A283450) | [Prime witnesses for exponents 101–125](Research/PrimePolynomialRange125.lean), [recurring runs with prescribed numbers of large prime factors](Research/RectangularPrimeFactors.lean), [lower growth of any total prime-witness sequence](Research/PrimeWitnessGrowth.lean), [irreducibility and simultaneous local admissibility](Research/PrimePolynomialIrreducible.lean), and [the exact count of excluded residues modulo each prime](Research/PrimePolynomialLocalFactors.lean). |
| Infection times in regular graphs (MathOverflow 264127) | [Strict comparison on every edge of the cubic complete bipartite graph](Research/CompleteBipartitePassage.lean), [hub-to-neighbor comparison in every even degree at least four](Research/RegularContactGraphs.lean), [the effect of deleting the direct contact clock](Research/DirectClock.lean), and [an exact count and comparison for three contacts](Research/ThreeContacts.lean). |
| Convexity of slice John ellipses | [A counterexample and its proof](Research/JohnEllipsoidSlices.lean). |
| Sophie Germain prime shifts | [Recurrence and density bounds](Research/SophieGermainPrimeShifts.lean). |
| Prime covers of exponential neighbors (A387060) | [Lower bounds on finite covers](Research/PrimeCoverObstructions.lean). |
| Harmonic-factorial sequence (A000276) | [Residues for every modulus, a sharp cutoff for divisibility by a prime, and a linear cutoff for every power](Research/HarmonicFactorialResidues.lean). |
| Solutions of `m ∣ k^m + k − 1` (A327468) | [Finiteness for fixed prime support](Research/PrimeDivisorsOfSolutions.lean), [all prime-power solutions, including the exact list for base eight](Research/PrimePowerSolutions.lean), and [the necessity of two unbounded prime divisors](Research/TwoLargePrimeDivisors.lean). |
| Idoneal numbers (A000926) | [Two necessary primality tests for the prime-square branch](Research/IdonealSquareTests.lean), [prime values at coprime shifts](Research/IdonealSquareShifts.lean), and [an explicit certificate excluding square candidates with prime base below 10000 and above 43](Research/IdonealSquareRange.lean). |
