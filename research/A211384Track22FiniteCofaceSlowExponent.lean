import A211384Track22FiniteCofaceSlowRoot

/-!
# An explicit exponent estimate for the size of the exceptional prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_fourth (ht : 16≤t) : t^4≤2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [Nat.pow_succ 2]
    calc
      (t+1)^4 ≤ 2*t^4 := by
        have hu := Nat.pow_le_pow_left (show 16*(t+1)≤17*t by omega) 4
        rw [Nat.mul_pow,Nat.mul_pow] at hu
        omega
      _ ≤ _ := by rw [Nat.mul_comm];exact Nat.mul_le_mul_right 2 ih

theorem slow_exponent (hl : 0<k) (ht : 16≤k.log2) (he : 8*b≤k.log2) :
    (2*k.log2+12)*(Nat.sqrt k+2)*b<k := by
  let t := k.log2
  have hv := Nat.le_trans (slow_fourth ht) ((Nat.le_log2
    (by omega : k≠0)).mp (Nat.le_refl _))
  have ha : t*t≤Nat.sqrt k := Nat.le_sqrt.mpr (by
    rw [show t*t*(t*t)=t^4 by ring]
    exact hv)
  have hm : 2≤t*t := le_trans (by omega : 2≤t) (Nat.le_mul_of_pos_right _ (by omega))
  have hp := Nat.mul_le_mul_right b (by omega : 2*t+12≤3*t)
  have hr := Nat.mul_le_mul_left t he
  rw [Nat.mul_assoc 3] at hp
  rw [Nat.mul_left_comm t 8] at hr
  change 8*(t*b)≤t*t at hr
  change (2*t+12)*(Nat.sqrt k+2)*b<k
  rw [Nat.mul_right_comm]
  have hx := Nat.mul_lt_mul_of_pos_right
    (show 2*((2*t+12)*b)<Nat.sqrt k by omega) (by omega : 0<Nat.sqrt k)
  rw [Nat.mul_assoc 2] at hx
  have hh := Nat.mul_le_mul_left ((2*t+12)*b) (by omega : Nat.sqrt k+2≤2*Nat.sqrt k)
  rw [Nat.mul_left_comm _ 2] at hh
  exact lt_of_le_of_lt hh (lt_of_lt_of_le hx (Nat.sqrt_le _))

end A211384Rounding
#print axioms A211384Rounding.slow_fourth
#print axioms A211384Rounding.slow_exponent
