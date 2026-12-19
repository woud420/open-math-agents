import A211384Track22OffsetKPowers

/-!
# An explicit base-dependent bound using only Lean core
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FirstWeak.offset_power_cap (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q)
    (hm : 0<m) (ht : t=2*m*z+1) (hr : IsPrime r) (he : t=r*r^i) :
    p<4*(t-1)*t := by
  apply Nat.lt_of_not_ge
  intro hp
  have ha : t-1=2*m*z := by omega
  rw [ha] at hp
  have hi : 6*(2*m)≤4*(2*m*z) := by
    rw [Nat.mul_left_comm 4,Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  exact h.offset_odd hz hm ht (Nat.le_trans (Nat.mul_le_mul_right _ hi) hp)
    (by rw [←Nat.mul_assoc, Nat.mul_assoc 4 (2*m) z];exact Nat.le_trans hp hl) hr he

theorem FirstWeak.offset_period_cap (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q)
    (hr : IsPrime r) (hc : ¬r∣2*z) : p<4*(r^z-1)*r^z := by
  obtain ⟨d,hd,hu,m,he⟩ := offset_period (by omega) hr hc
  have hb := Nat.one_lt_pow (by omega : d≠0) hr.large
  have hf := Nat.pow_le_pow_of_le hr.large hu
  have hm : 0<m := Nat.pos_of_mul_pos_left (by omega : 0<2*z*m)
  have ht : r^d=2*m*z+1 := by rw [Nat.mul_right_comm 2 m z];omega
  have ha := h.offset_power_cap hz hl hm ht hr
    (by rw [←Nat.pow_succ',show (d-1).succ=d by omega] : r^d=r*r^(d-1))
  exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hf)

theorem FirstWeak.offset_explicit (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q) :
    p<4*((2*z-1)^z-1)*(2*z-1)^z := by
  obtain ⟨r,hr,hd⟩ := prime_factor (by omega : 1<2*z-1)
  have hh := hr.large
  have hi := Nat.le_of_dvd (by omega : 0<2*z-1) hd
  have hc : ¬r∣2*z := by
    intro hu
    have := Nat.le_of_dvd (by omega : 0<2*z-(2*z-1)) (Nat.dvd_sub hu hd)
    omega
  have hu := Nat.pow_le_pow_left hi z
  exact Nat.lt_of_lt_of_le (h.offset_period_cap hz hl hr hc)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hu)

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_power_cap
#print axioms A211384Rounding.FirstWeak.offset_period_cap
#print axioms A211384Rounding.FirstWeak.offset_explicit
