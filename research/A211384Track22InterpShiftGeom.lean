import A211384Track22InterpShiftRange

/-!
# A second family of shifts with upper interval length independent of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Sum of powers in the factorization of r^(j+1) - k^(j+1). -/
def shift_sum (r k : Nat) : Nat → Nat
| 0 => 1
| j+1 => r^(j+1)+k*shift_sum r k j

theorem shift_sum_pos (hr : 0<r) (k j : Nat) : 0<shift_sum r k j := by
  cases j with
  | zero => exact Nat.zero_lt_one
  | succ j =>
    rw [shift_sum]
    have := Nat.pow_pos (n:=j+1) hr
    omega

theorem shift_sum_mul (hl : k<r) (j : Nat) :
    (r-k)*shift_sum r k j+k^(j+1)=r^(j+1) := by
  induction j with
  | zero =>
    rw [shift_sum,Nat.mul_one,Nat.pow_one,Nat.pow_one]
    omega
  | succ j ih =>
    rw [shift_sum,Nat.mul_add,Nat.mul_left_comm (r-k) k,Nat.pow_succ' (m:=k) (n:=j+1),
      Nat.add_assoc,←Nat.mul_add,ih,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    exact (Nat.pow_succ' ..).symm

theorem Prior.geometric_shift (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hk : 0<k) (hl : k<r) (ho : t≠2 ∨ ¬2∣r-k) (hn : t*r^(j+2)<n)
    (hh : 2*a (t*r^(j+2)-1)<a (t*r^(j+2))) :
    let d := shift_sum r k (j+1)
    let e := r^(j+2)-k^(j+2)
    2*a e*Q t d < a (r^(j+2))*Q t (r^(j+1)) ∧
    2*a e*a (r^(j+1)) < a (r^(j+2))*a d := by
  have hx := Nat.one_lt_pow (by omega : j+1≠0) hr.large
  have he := h.power_tie hr ht hx (hr.power_cover r (j+1)) (by rwa [←Nat.pow_succ'])
    (by rwa [←Nat.pow_succ'])
  rw [←Nat.pow_succ'] at he
  have ha : (r-k)*shift_sum r k (j+1)+k^(j+2)=r^(j+2) := shift_sum_mul hl (j+1)
  have hb := Nat.pow_pos (n:=j+2) hk
  have hv : r^(j+1)<shift_sum r k (j+1) := by
    rw [shift_sum]
    have := Nat.mul_pos hk (shift_sum_pos (by omega : 0<r) k j)
    omega
  have hi := h.shift_window ht hx hv (by omega : 0<r-k) ho
    (by omega : (r-k)*shift_sum r k (j+1)<r^(j+2)) hn he hh
  rwa [show (r-k)*shift_sum r k (j+1)=r^(j+2)-k^(j+2) by omega] at hi

end A211384Rounding
#print axioms A211384Rounding.shift_sum_pos
#print axioms A211384Rounding.shift_sum_mul
#print axioms A211384Rounding.Prior.geometric_shift
