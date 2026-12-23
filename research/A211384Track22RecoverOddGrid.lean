import A211384Track22RecoverOddFit

/-!
# Combining the three divisor terms into two copies of a half interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FitPair.first (hf : FitPair p s r) (h : Prior n) (hr : 1 < r)
    (ht : 0 < t) (hl : p*(s*(r*t)) ≤ 2*w) (hn : w < n) :
    ∃ m, 0 < m ∧ 2*m ≤ p ∧
      a (p*(s*t))*a (p*(r*t)) ≤ a w*a (m*(r*t)) := by
  obtain ⟨u,v,m,hu,hv,ho,hm,hp,ha,hb,hc⟩ := hf
  have hh := Nat.mul_le_mul_right (r*t) hc
  simp only [Nat.mul_assoc] at hh
  have hx : 1 < m*(r*t) := hr.trans_le ((Nat.le_mul_of_pos_right r ht).trans
    (Nat.le_mul_of_pos_left _ hm))
  refine ⟨m,hm,hp,h.origin_short_product hu hv hx ho (by omega) ?_ ?_ (by omega) le_rfl⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right t ha
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (r*t) hb

theorem FitPair.pair (hf : FitPair p s r) (h : Prior n) (hs : IsPrime s)
    (ho : 2 < s) (hr : 1 < r) (ht : 0 < t) (hl : p*(s*(r*t)) ≤ 2*w) (hn : w < n) :
    a (p*(s*t))*a (p*(r*t))*a (s*(r*t)) ≤ a w*a w*a (r*t) := by
  obtain ⟨m,hm,hp,hh⟩ := hf.first h hr ht hl hn
  have hh' := (Nat.mul_le_mul_right (s*(r*t)) hp).trans hl
  rw [Nat.mul_assoc] at hh'
  have he := h.origin_short_product hm (by omega : 0 < s)
    (hr.trans_le (Nat.le_mul_of_pos_right r ht)) (.inr (odd_prime_not_even hs ho))
    (lt_of_le_of_lt (by omega : m*(s*(r*t)) ≤ w) hn) le_rfl le_rfl (by omega : m*(s*(r*t)) ≤ w) le_rfl
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [Nat.mul_assoc, Nat.mul_assoc (a w) (a w)]
  exact Nat.mul_le_mul_left _ he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FitPair.first
#print axioms A211384Rounding.LastFall.FitPair.pair
