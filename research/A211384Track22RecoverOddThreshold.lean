import A211384Track22RecoverOddProduct

/-!
# A large exceptional jump forces nearly quadratic growth on a shorter interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def EarlierSquares (w : ℕ) := ∀ j, 1 < j → j < w → a (2*j) ≤ a j ^ 2

theorem EarlierSquares.lower (hs : EarlierSquares w) (h : Prior n) (ht : 0 < t)
    (hl : 105*t ≤ 2*w) (hn : w < n) (hi : 15*t ≤ 4*i) (hu : 12*i ≤ w)
    (hx : u*a (2*i) ≤ a (5*t)^2) :
    u*(a (15*t)*a (21*t))^3 ≤ (a (5*t)*a (7*t)*a w)^3 := by
  have hy := hs (7*t) (by omega) (by omega)
  have hz := hs (14*t) (by omega) (by omega)
  rw [show 2*(7*t)=14*t by omega] at hy
  have hh := low_cube h ht hl hn hi hu hx
    (by rwa [Nat.one_mul] : 1*a (14*t) ≤ a (7*t)^2)
    (by rw [Nat.one_mul];exact (term_mono (by omega)).trans hz :
      1*a (21*t) ≤ a (14*t)^2)
  simpa only [Nat.mul_one] using hh

theorem EarlierSquares.near (hs : EarlierSquares w) (h : Prior n) (ht : 0 < t)
    (hl : 105*t ≤ 2*w) (hn : w < n) (hi : 15*t ≤ 4*i) (hu : 12*i ≤ w)
    (he : (35*t).primeFactors.erase 3 = {7,5})
    (hm : a w*a w < b*modulus (105*t)) :
    a (5*t)^2 < b^3*a (2*i) := by
  by_contra! hx
  have hh := hs.lower h ht hl hn hi hu hx
  rw [←Nat.mul_pow] at hh
  have hb := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hh
  have ha := Nat.mul_le_mul_left b (last_mod ht he)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at ha
  have hc := ha.trans (Nat.mul_le_mul hb (term_mono (by omega : 35*t ≤ w)))
  have hd := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hm
    (positive (by omega : 0 < 5*t))) (positive (by omega : 0 < 7*t))
  exact hd.not_ge (hc.trans (le_of_eq (by ac_rfl)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.EarlierSquares.lower
#print axioms A211384Rounding.LastFall.EarlierSquares.near
