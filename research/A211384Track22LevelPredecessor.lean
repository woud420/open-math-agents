import A211384Track22LevelEarlier

/-!
# The greedy predecessor saves a strict quotient decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem level_gap {U W : Nat} (hu : 0<U) (hh : W<U)
    (hd : residual U W∣m) (hm : 0<m) :
    W*m≤U*(m-1) := by
  have he := Nat.le_of_dvd (by omega : 0<U-W)
    (Nat.dvd_sub (Nat.gcd_dvd_left U W) (Nat.gcd_dvd_right U W))
  have hv := Nat.mul_le_mul (Nat.le_of_dvd hm hd) he
  rw [residual_mul,Nat.mul_sub,Nat.mul_comm m U,Nat.mul_comm m W] at hv
  have := Nat.le_mul_of_pos_right U hm
  rw [Nat.mul_sub_one]
  omega

theorem level_prev (hp : 0<p) (hz : 3≤z) (hl : Q p z<b)
    (hd : residual b (Q p z)∣multiplier z) :
    Q p (z-1)<b := by
  have ht := mul_pos_of_step (by omega : 0<z)
  have he := level_gap (by omega) hl hd ht
  have hv := Nat.mul_le_mul_right (modulus z) he
  rw [Nat.mul_assoc,multiplier_eq (by omega : 0<z),quot,Nat.mul_assoc b,
    Nat.sub_mul,multiplier_eq (by omega : 0<z),Nat.one_mul] at hv
  have hh := step_le hz
  have h₁ := Nat.le_trans hv (Nat.mul_le_mul_left _ (by omega : a z-modulus z≤a (z-1)))
  have h₂ := gap (Nat.mul_le_mul_left p (by omega : z-1≤z))
  rw [Nat.mul_sub,Nat.mul_one] at h₂
  have := Nat.le_mul_of_pos_right p (by omega : 0<z)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [quot,Nat.mul_sub,Nat.mul_one]
  omega

theorem Peak.charge_prev (h : Peak p q z) (hc : PrevCharge p q z 1) :
    Q p (q*z-1)<Q p z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have hh := hc.payment hp h.pair.right hz
  rw [Nat.one_mul] at hh
  have hv : lossDiv p q z∣multiplier (q*z) := by
    rw [need_greedy (by omega) (by omega) (by omega)]
    exact Nat.dvd_trans (residual_dvd ..) hh
  exact level_prev (by omega) (by have := lt_index hq (by omega : 0<z);omega) h.loss hv

end A211384Rounding
#print axioms A211384Rounding.level_gap
#print axioms A211384Rounding.level_prev
#print axioms A211384Rounding.Peak.charge_prev
