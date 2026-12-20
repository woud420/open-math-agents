import A211384Track22CofaceThirdsCost

/-!
# Repeating the tripling comparison to remove the interval hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.pair_power_price (h : Prior n) (hr : IsPrime r) (hs : 1<s) (hx : 1<x)
    (hn : r*(s*x)≤n) (ha : b*a (r*(s*x)-1)<c*modulus (r*(s*x)))
    (hk : 3^k<r*s) (hk' : 0<k) :
    (b*G r s x)^k*a x < (c*C r s x)^k*a (r*(s*x)-1) := by
  have he := Nat.pow_lt_pow_left (h.pair_amount hr hs (by omega) hn ha) (by omega : k≠0)
  rw [Nat.mul_pow (c*_)] at he
  have hd := Nat.mul_lt_mul_of_pos_right he (positive (by omega : 0<x))
  rw [Nat.mul_assoc] at hd
  exact Nat.lt_of_lt_of_le hd (Nat.mul_le_mul_left _ (h.pair_iterations hx hn hk))

theorem Prior.pair_power_square (h : Prior n) (hr : IsPrime r) (hs : 1<s) (hx : 1<x)
    (hn : r*(s*x)≤n) (ha : a (r*(s*x)-1)^2<modulus (r*(s*x)))
    (hk : 3^(k+1)<r*s) :
    a (r*(s*x)-1)^k*G r s x^(k+1)*a x<C r s x^(k+1) := by
  rw [Nat.pow_two] at ha
  have he := h.pair_power_price hr hs hx hn (b:=a (r*(s*x)-1)) (c:=1) (by rw [Nat.one_mul];exact ha)
    hk (by omega)
  rw [Nat.one_mul,Nat.mul_pow,Nat.pow_succ (n:=a _),Nat.mul_right_comm _ (a _),
    Nat.mul_right_comm _ (a (r*(s*x)-1)) (a x)] at he
  exact Nat.lt_of_mul_lt_mul_right he

end A211384Rounding
#print axioms A211384Rounding.Prior.pair_power_price
#print axioms A211384Rounding.Prior.pair_power_square
