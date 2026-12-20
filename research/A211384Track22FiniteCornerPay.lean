import A211384Track22FiniteCornerDescent

/-!
# The first two common factors pay for the earlier interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_linear (hx : 15≤x) : 3*x≤a x := by
  by_cases he : x<18
  · have := term_mono (by omega : 15≤x)
    rw [show a 15=56 by decide] at this
    omega
  have hh := Nat.le_trans (growth.scale (by decide : 0<18) (x/18))
    (term_mono (by omega : x/18*18≤x))
  rw [show a 18=120 by decide,Nat.mul_comm _ 120] at hh
  omega

theorem corner_pay (hp : 1<p) (hr : p<r) (_hs : r<s) (ht : s<t)
    (hf : 5≤s) (hx : 0<x) :
    8*(p*(r*(s*(t*x))))≤a ((r*s)*x)*a ((r*t)*x) := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3≤r) hf) hx
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3≤r) (by omega : 5≤t)) hx
  have h₃ := Nat.mul_le_mul (corner_linear h₁) (corner_linear h₂)
  apply Nat.le_trans _ h₃
  have h₄ := Nat.le_trans (Nat.mul_le_mul (by omega : 8≤3*3) (Nat.le_of_lt hr))
    (Nat.le_mul_of_pos_right _ hx)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (r*(s*(t*x))) h₄) (Nat.le_of_eq (by ac_rfl)))

theorem corner_lcm (hp : IsPrime p) (hr : p<r) (hs : r<s) (ht : s<t) (hf : 5≤s)
    (hx : 0<x) (hc : SpanSupport p r s t x) :
    8*(p*(r*(s*(t*x))))*modulus (p*(r*(s*(t*x))))*a (s*(t*x))≤
      a (r*(s*(t*x)))*a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x))) := by
  have := hp.large
  have hh := span_lcm hp (by omega) (by omega) (by omega) hx hc
  simp only [Nat.mul_assoc] at hh ⊢
  have hw := corner_pay hp.large hr hs ht hf hx
  simp only [Nat.mul_assoc] at hw
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (modulus (p*(r*(s*(t*x))))*a (s*(t*x))) hw)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh))

end A211384Rounding
#print axioms A211384Rounding.corner_linear
#print axioms A211384Rounding.corner_pay
#print axioms A211384Rounding.corner_lcm
