import A211384Track22SpreadLarge
import A211384Track22FiniteOneSeventeen

/-!
# Least prime alternatives for an odd jump in residue one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_spread_split (b c t : Nat) :
    ∃ u K, ∀ n p A, OddBand n b (p*A) → IsPrime p →
      (∀ q, Factor (p*A) q → p≤q) → a (p*A)≤c*modulus (p*A) →
      u≤p*A → (p*A)%3=1 →
      (∀ d, d∣p*A → t≤d → d<p*A → d%3=1 → Q 2 (d-1)≤b) →
      p.log2<100000000000 ∨ FourOrLess (p*A) ∨ ∃ r z, IsPrime r ∧ p*A=r*z ∧ z≤K := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.spread_split b c t
  refine ⟨u,0,?_⟩
  intro n p A h _ _ _ hy
  have := hu n h.before
  have := h.low.2.1
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_spread_split
