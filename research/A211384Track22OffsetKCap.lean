import A211384Track22OffsetKFlat

/-!
# The smaller prime is bounded by a prime or semiprime in a progression
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FirstWeak.offset_prime_sharp (h : FirstWeak p q z) (hz : 3≤z)
    (hk : 1<k) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q) :
    ¬IsPrime t := by
  intro hr
  have hf := h.offset_triple (t:=t) hz hk (by decide : 0<1) (by rw [Nat.mul_one];exact ht)
    (by rw [Nat.mul_one];exact hp) (by rw [Nat.mul_one];exact hq)
  rw [Nat.mul_one,Nat.one_mul] at hf
  have hb := lt_index hk (by omega : 0<z)
  have hi := prime_step hr (by omega)
  rw [show t-1=k*z by omega] at hi
  have := positive (by omega : 0<z)
  omega

theorem FirstWeak.offset_sharp_cap (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q)
    (hk : 1<k) (ht : t=k*z+1) (hr : IsPrime t) : p<4*(t-1)*t := by
  apply Nat.lt_of_not_ge
  intro hp
  have ha : t-1=k*z := by omega
  rw [ha] at hp
  have hi : 6*k≤4*(k*z) := by
    rw [Nat.mul_left_comm,Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  exact h.offset_prime_sharp hz hk ht (Nat.le_trans (Nat.mul_le_mul_right _ hi) hp)
    (by rw [←Nat.mul_assoc, Nat.mul_assoc 4 k z];exact Nat.le_trans hp hl) hr

theorem FirstWeak.offset_pair_cap (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q)
    (hm : 0<m) (ht : t=2*m*z+1) (hr : IsPrime r) (hs : IsPrime x) (he : t=r*x) :
    p<4*(t-1)*t := by
  apply Nat.lt_of_not_ge
  intro hp
  have ha : t-1=2*m*z := by omega
  rw [ha] at hp
  have hi : 6*(2*m)≤4*(2*m*z) := by
    rw [Nat.mul_left_comm 4,Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  have hh := h.offset_four hz hm ht (Nat.le_trans (Nat.mul_le_mul_right _ hi) hp)
    (by rw [←Nat.mul_assoc, Nat.mul_assoc 4 (2*m) z];exact Nat.le_trans hp hl)
  rw [Nat.mul_assoc 2 m] at ht
  have h₁ := Nat.le_mul_of_pos_left (m*z) (by decide : 0<2)
  have h₃ := Nat.le_mul_of_pos_right p (by have := h.pair.right.large;omega : 0<q)
  have h₄ := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  have h₅ := Nat.le_mul_of_pos_right (4*(2*m*z)) (by omega : 0<t)
  rw [Nat.mul_assoc 2 m] at h₅ hp
  have := Nat.mul_pos hm (by omega : 0<z)
  have h₆ := A211384Rounding.offset_semi h.before.prior hr hs (he.symm.trans ht) (by omega)
  rw [←ht] at h₆
  exact Nat.not_le_of_lt hh.2 h₆

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_prime_sharp
#print axioms A211384Rounding.FirstWeak.offset_sharp_cap
#print axioms A211384Rounding.FirstWeak.offset_pair_cap
