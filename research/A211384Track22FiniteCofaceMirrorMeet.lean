import A211384Track22FiniteCofaceMirrorSide

/-!
# A gain shared between distinct rows descends to the gcd of their indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_common_gain (hp : 0<p) (hi : 0< i) (hj : 0<j)
    (ht : IsPrime t) (hl : p*(p*i)≤n) (hr : p*(p*j)≤n)
    (hg : Nat.gcd (p*Nat.gcd i j) i=Nat.gcd i j)
    (hg' : Nat.gcd (p*Nat.gcd i j) j=Nat.gcd i j)
    (hm : ¬MirrorClash (p*(p*i)) (p*(p*j)) b t)
    (hm' : ¬MirrorClash (p*Nat.gcd i j) i b t)
    (hm'' : ¬MirrorClash (p*Nat.gcd i j) j b t) :
    min ((riseNum p p i).factorization t) ((riseNum p p j).factorization t)≤
      (riseNum p p (Nat.gcd i j)).factorization t+2*mirrorLevy b t n := by
  have hx := Nat.gcd_pos_of_pos_left j hi
  have hi' := Nat.mul_pos hp hi
  have hj' := Nat.mul_pos hp hj
  have hu := mirror_q_common hp hi' hj' ht hl hr hm
  rw [Nat.gcd_mul_left] at hu
  have hv := le_trans (Nat.le_mul_of_pos_left _ hp) hl
  have hw := le_trans (Nat.mul_le_mul_left p (Nat.le_of_dvd hi (Nat.gcd_dvd_left i j))) hv
  have ha := mirror_q_floor hp hi hx (Nat.gcd_dvd_left i j) ht hw
    (le_trans (Nat.le_mul_of_pos_left _ hp) hv) hg hm'
  have hb := mirror_q_floor hp hj hx (Nat.gcd_dvd_right i j) ht hw
    (le_trans (Nat.le_mul_of_pos_left _ hp) (le_trans (Nat.le_mul_of_pos_left _ hp) hr)) hg' hm''
  unfold riseNum
  rw [joint_value_residual (q_pos hp hi') (q_pos hp hi),
    joint_value_residual (q_pos hp hj') (q_pos hp hj),
    joint_value_residual (q_pos hp (Nat.mul_pos hp hx)) (q_pos hp hx)]
  omega

end A211384Rounding
#print axioms A211384Rounding.mirror_common_gain
