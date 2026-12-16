import A211384SuperTripleWalkTransfer
import A211384SuperTripleWalkTotient
import A211384SuperTriplePlateauLarge

/-!
# Uniform growth on every fixed power scale
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Walk
variable {n k u v i D : ℕ}

open PairWindow

theorem scales (D : ℕ) :
    ∃ E : ℕ, 0<E ∧ ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, x^(D+1) ≤ y^D → a x^(E+1) < a y^E :=
  Plateau.scales pullback dense D

theorem all_rows (D : ℕ) :
    ∃ E : ℕ, 0<E ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p : ℕ, p.Prime → p ∣ n → n ≤ p^(D+1) →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      n^k < row n p ∧ a (2*n) < (4*row n p)^(E+1) :=
  Plateau.large pullback dense D

theorem triples (D : ℕ) :
    ∃ E : ℕ, 0<E ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p q r : ℕ, p ≤ q → q ≤ r → p.Prime → q.Prime → r.Prime →
      n = p*q*r → n ≤ p^(D+1) → Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ t : ℕ, t.Prime → t ∣ n →
      n^k < row n t ∧ a (2*n) < (4*row n t)^(E+1) :=
  Plateau.triple_rows pullback dense D

end Walk

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Walk.scales
#print axioms SuperGrowth.Triple.Walk.all_rows
#print axioms SuperGrowth.Triple.Walk.triples
