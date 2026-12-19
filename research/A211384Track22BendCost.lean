import A211384Track22Bend

/-!
# Bounding both rounded quotients on a whole base interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def Test.cost (r : Test) (b : Nat) := r.top*envelope r.xp r.xq r.kp r.kq b

theorem Test.cost_le (r : Test) (hb : 0<b) (hc : b≤x) (hd : x≤c)
    (hl : r.cost b<r.left*b) (hh : r.cost c<r.left*c) :
    r.cost x<r.left*x := by
  have step (y : Nat) (hy : r.cost y<r.left*y)
      (hm : envelope r.xp r.xq r.kp r.kq x*y≤envelope r.xp r.xq r.kp r.kq y*x) :
      r.cost x<r.left*x := by
    have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r.top hm)
      (by rw [←Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_right hy (by omega : 0<x))
    rw [←Nat.mul_assoc,Nat.mul_right_comm r.left] at this
    exact Nat.lt_of_mul_lt_mul_right this
  exact (endpoint hc hd).elim (step b hl) (step c hh)

theorem scaled_upper (b x k g : Nat) :
    side x k g b*b≤x+k*b := by
  refine Nat.le_trans (Nat.mul_le_mul_right b (Nat.div_mul_le_self ..)) ?_
  rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem Test.blocked (r : Test) (hx : r.cost r.value<r.left*r.value) :
    ¬r.fits r.value := by
  intro hf
  have hh := Nat.mul_le_mul_right r.value hf
  unfold Test.cost envelope at hx
  rw [Nat.mul_assoc r.top,Nat.mul_right_comm _ r.value r.value] at hh
  have hs := Nat.mul_le_mul (scaled_upper r.value r.xp r.kp r.gcd)
    (scaled_upper r.value r.xq r.kq r.gcd)
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hs
  exact Nat.not_le_of_lt hx (Nat.le_trans hh (Nat.mul_le_mul_left r.top hs))

theorem Test.below (r : Test) (hb : r.value≤b) (hl : r.cost b<r.left*b) :
    ¬r.fits b := by
  intro hf
  have hs := Nat.mul_le_mul (scaled_upper b r.xp r.kp r.gcd)
    (scaled_upper b r.xq r.kq r.gcd)
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hs
  have hh := Nat.mul_le_mul_right b
    (Nat.le_trans hf (Nat.mul_le_mul_left r.top (Nat.mul_le_mul_left _ hb)))
  rw [Nat.mul_assoc r.top] at hh
  exact Nat.not_le_of_lt hl (Nat.le_trans hh (Nat.mul_le_mul_left r.top hs))

theorem Test.decreasing (r : Test) (hb : 0<b) (hl : r.cost b<r.left*b)
    (hk : r.kp*r.kq*r.value*b≤r.xp*r.xq) (hv : r.fits r.value) :
    ¬r.fits b := by
  rcases Nat.le_total r.value b with hh|hh
  · exact r.below hh hl
  have he := Nat.mul_le_mul_left r.top (endpoint_lower hh hk)
  rw [←Nat.mul_assoc,←Nat.mul_assoc r.top _ r.value] at he
  have hr : 0<r.value := by omega
  have hs := Nat.lt_of_le_of_lt he (Nat.mul_lt_mul_of_pos_right hl hr)
  rw [Nat.mul_right_comm r.left] at hs
  exact False.elim (r.blocked (Nat.lt_of_mul_lt_mul_right hs) hv)

end A211384Rounding
#print axioms A211384Rounding.Test.cost_le
#print axioms A211384Rounding.scaled_upper
#print axioms A211384Rounding.Test.blocked
#print axioms A211384Rounding.Test.below
#print axioms A211384Rounding.Test.decreasing
