import A211384Track22RecoverOddGrid

/-!
# Cancelling the full common divisor term in an odd triple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem triple_mod (hp : IsPrime p) (hs : 0 < s) (hr : 0 < r)
    (hg : s < r) (ht : 0 < t) (he : (s*(r*t)).primeFactors.erase p = {r,s}) :
    modulus (p*(s*(r*t)))*a (s*t)*a (r*t) ≤
      a (p*(s*t))*a (p*(r*t))*a (s*(r*t)) := by
  have hb := orbit_shares_bound hp (Nat.mul_pos hs (Nat.mul_pos hr ht))
  rw [orbitShares,he,prod_insert (by simp;omega),prod_singleton,
    Nat.mul_div_cancel_left _ hs,Nat.mul_left_comm s r t,
    Nat.mul_div_cancel_left _ hr,Nat.mul_left_comm r s t] at hb
  refine (Nat.mul_le_mul_right (a (r*t)) (Nat.mul_le_mul_right (a (s*t)) hb)).trans ?_
  rw [←quot p (s*t),←quot p (r*t)]
  exact le_of_eq (by ac_rfl)

theorem FitPair.modulus_bound (hf : FitPair p s r) (h : Prior n)
    (hp : IsPrime p) (hs : IsPrime s) (ho : 2 < s) (hg : s < r)
    (ht : 0 < t) (he : (s*(r*t)).primeFactors.erase p = {r,s})
    (hl : p*(s*(r*t)) ≤ 2*w) (hn : w < n) :
    modulus (p*(s*(r*t)))*a (s*t) ≤ a w*a w := by
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0 < r) ht))
  exact (triple_mod hp (by omega) (by omega) hg ht he).trans
    (hf.pair h hs ho (by omega) ht hl hn)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.triple_mod
#print axioms A211384Rounding.LastFall.FitPair.modulus_bound
