import A211384ScaleStrongDrop

/-!
# The uniform normalized product follows from prime dilations

For x,y≥2 put P equal to the product of their adjacent increments.
If P>1 and P a(n)≤a(x)a(y) with xy≤n, then some triple (p,q,d)
with p,q prime, d≥2 and pqd<n satisfies
  a(pqd)a(d)<a(pd)a(qd).
If p=q=2 the witness d must be a power of two.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy

variable {x y n : ℕ}

theorem LightPair.prime_reduction (h : LightPair x y) (hxy : x*y≤n) :
    StrongPrimeDrop n := by
  obtain ⟨u,v,hu,hv,h₀⟩ := h.threshold
  have h₁ := (Nat.mul_lt_mul_of_pos_right hu h₀.right).trans_le (Nat.mul_le_mul_left x hv.le)
  exact h₀.strong_obstruction h.jump (h₁.trans_le hxy)

theorem strict_of_no_prime_drop (hx : 2≤x) (hy : 2≤y)
    (hxy : x*y≤n) (hg : 1< incrementAt x*incrementAt y)
    (hn : ¬StrongPrimeDrop n) :
    a x*a y< incrementAt x*incrementAt y*a n := by
  by_contra! hs
  have h : LightPair x y := ⟨hx,hy,hg,
    (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
  exact hn (h.prime_reduction hxy)

end A211384Global
#print axioms A211384Global.strict_of_no_prime_drop
