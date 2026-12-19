import A211384Track22EvenSteps

/-!
# Distance restrictions from every common divisor of two indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem block_gain (hm : 0<m) (hu : 0<u) (hl : u≤v) :
    a (m*u)+(v-u)*a m≤a (m*v) := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hh : u=v+1
    · subst u
      simp
    have := ih (by omega)
    have hh := gap (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left (by omega : v<v+1) hm))
    have hi := Nat.mul_lt_mul_of_pos_left (by omega : v<v+1) hm
    have := Nat.le_of_dvd (by omega : 0<a (m*(v+1))-a (m*v))
      (Nat.dvd_sub (divides (Nat.dvd_mul_right ..)) (divides (Nat.dvd_mul_right ..)))
    rw [show v+1-u=v-u+1 by omega,Nat.succ_mul]
    omega

theorem Crossing.block_distance (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z))
    (hm : 1<m) (hu : i-1≤m*u) (hv : m*v≤z) :
    (v-u)*(a m-m)<d := by
  obtain ⟨_,hh,hs⟩ := h.witness hi hl hd hf
  have hp := Nat.pos_of_dvd_of_pos hd (positive (by omega))
  by_cases ht : u≤v
  · have ht' : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<m*u)
    have := block_gain (by omega : 0<m) ht' ht
    have := gap hu
    have := gap hv
    rw [Nat.mul_sub,Nat.mul_comm (v-u) m,Nat.mul_sub]
    have := Nat.mul_le_mul_left m ht
    omega
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mul]
  exact hp

theorem Crossing.at_multiples (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z)) (hm : 1<m) :
    (z/m-((i-2)/m+1))*(a m-m)<d := by
  have hv := Nat.div_add_mod (i-2) m
  have ht := Nat.mod_lt (i-2) (by omega : 0<m)
  exact h.block_distance hi hl hd hf hm (by rw [Nat.mul_succ];omega) (Nat.mul_div_le ..)

end A211384Rounding
#print axioms A211384Rounding.block_gain
#print axioms A211384Rounding.Crossing.block_distance
#print axioms A211384Rounding.Crossing.at_multiples
