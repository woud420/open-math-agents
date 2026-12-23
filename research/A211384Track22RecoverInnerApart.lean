import A211384Track22RecoverInnerSize

/-!
# Separated intervals cannot supply the second jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem inner_apart (h : Prior n) (hc : TieLeast p (p*x)) (hx : 0 < x)
    (hl : p*x ≤ 2*y) (hn : y < n) (hw : (2^128)^4 ≤ w) (hy : w ≤ 21*y)
    (ha : Apart p x) : 8*w^4*modulus (p*x) ≤ a y^2 := by
  have hp := hc.1.large
  have hh := Nat.mul_le_mul_right x (show 2 ≤ p by omega)
  have hu := inner_price hp ((apart_floor hc hx ha).trans hl) hw hy
  have he := gap_divisors h hc hx (by omega) hn ha
  have hs := (Nat.mul_le_mul_left (8*w^4) he)
  rw [←Nat.mul_assoc (8*w^4) _ (a y),Nat.mul_left_comm (8*w^4)] at hs
  have hv := (hs.trans (Nat.mul_le_mul_right _ hu)).trans (Nat.mul_le_mul_right (a y)
    (Nat.pow_le_pow_left (Nat.le_add_right y 1470) 16))
  have hm := Nat.le_of_mul_le_mul_left hv (Nat.pow_pos (by omega))
  apply (Nat.mul_le_mul_left (8*w^4) (orbit_shares_bound hc.1 hx)).trans
  rw [←Nat.mul_assoc,Nat.pow_two]
  exact Nat.mul_le_mul hm (term_mono (by omega))

theorem inner_product (h : Prior n) (hn : y < n) (hw : (2^128)^4 ≤ w)
    (hy : w ≤ 21*y) (hd : 0 < d) (hp : IsPrime p) (hh : p < s)
    (hc : r < p*s) (hu : y < p*(s*(r*d))) (hl : p*(s*(r*d)) ≤ 2*y)
    (hm : modulus (p*(s*(r*d)))*a (s*d) ≤ a y*a y) :
    8*w^4*modulus (p*(s*(r*d))) ≤ a y^2 := by
  have hk := hu.le.trans (close_size hh.le hd hc)
  have hf : 0 < r := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu)))
  have hg := Nat.mul_le_mul_right (s*(r*d)) (show 2 ≤ p from hp.large)
  have hb := Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left d hf)
  have he := close_power h (by omega : s*d < n) hw (hy.trans (Nat.mul_le_mul_left _ hk))
  rw [Nat.mul_comm (8*w^4),Nat.pow_two]
  exact (Nat.mul_le_mul_left _ he).trans hm

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.inner_apart
#print axioms A211384Rounding.LastFall.inner_product
