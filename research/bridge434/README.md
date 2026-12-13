# A211384 on Lean 4.34.1

The bridge uses one definition of the sequence for the analytic growth
and effective abc proofs. At any sufficiently large prime p with a unit
step at p², set A = a(p²), B = A−1, X = a(p), and Y = a(p−1).

* [A211384Bridge](A211384Bridge.lean) proves X² < A and A < M¹⁰⁰, where
  M is the product of distinct primes outside XY of multiplicity 1 to 6
  in AB. It locates a large such prime in a rounding multiplier.
* [A211384BridgePrune](A211384BridgePrune.lean) retains a product greater
  than A^(1/200) after removing primes at most (log₄ A)/400 and prime
  divisors of any positive Z with Z⁴⁰⁰ ≤ A. This also holds with
  multiplicity 1 or 2 outside X.
* [A211384BridgeShort](A211384BridgeShort.lean) combines the growth
  bound at the short endpoint with the same pruning estimate outside
  a(p(p−1)) when A − a(p(p−1)) < X².

These are necessary conditions. They do not exclude every prime square.

## Rebuild

Use Python 3.9 or newer, a local [Mathlib v4.36.0 source tree](https://github.com/leanprover-community/mathlib4/tree/v4.36.0),
and the [OpenAI Math Lean project at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
with its pinned Lean 4.34.1 and Mathlib. From the latter project's
`lean` directory, set `research` to the absolute path of this directory's
parent and `mathlib436` to the absolute path of the v4.36.0 source tree.

```sh
lake build OAI.NumberTheory.ABC.Effective.Main
out=$(mktemp -d)
python3 "$research/bridge434/prepare.py" --mathlib "$mathlib436" --output "$out"
lake env python3 "$research/bridge434/build.py" --output "$out"
```

Use a fresh output directory for each check. The scripts leave the
source trees alone. The build prints the axiom reports and writes
a log beside every generated Lean file. Pass `--jobs 1` to the build
script for lower peak memory use. To compare generated sources
without writing, repeat the preparation command with `--check`.

The generator checks SHA-256 hashes before adapting four
Apache-2.0 Mathlib files from v4.36.0, retaining their notices.
It supplies two small compatibility lemmas, adapts the imports,
and reuses `A211384ABCSequence` for all three arguments. The
[research notes](../A211384Results.md) describe the standalone proofs.
