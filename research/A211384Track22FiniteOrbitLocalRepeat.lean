import A211384Track22FiniteOrbitLocalCount

/-!
# Repeated doubling after the first block of consecutive intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_repeat (h : Peak p q z) (hi : 2≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hz : w<z) (hw : 8*i*(z-w)≤w)
    (hy : 2^m*(2*(i*w))≤y+i*w) (hn : y<p*q*z) :
    a z^(i*m+(i-2))*a z≤a w^(i*m+(i-2))*a y := by
  have h₀ := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  have he := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have h₁ := h.before.repeat_odd (by omega : 1< i*w)
    (by decide : 0<1) (by decide) hy hn
  rw [Nat.one_mul] at h₁
  have h₂ := h.orbit_local_double (by omega : 0< i) hp hq hz hw
  have h₃ : a z^(i-2)*a z≤a w^(i-2)*a (i*w) := by
    have ht : 8*(2+(i-2))*(z-w)≤w := by rwa [show 2+(i-2)=i by omega]
    have hg : 8*((2+(i-2))*(2+(i-2)))≤32*i^2 := by
      rw [show 2+(i-2)=i by omega,sq]
      omega
    have hu := h.orbit_local_power (by decide : 0<2) (le_trans hg hp) (le_trans hg hq) hz
      (le_trans (Nat.mul_le_mul_right _ (by omega)) ht)
    rw [show 2+(i-2)=i by omega] at hu
    have hs := Nat.le_mul_of_pos_left (z-w) (by omega : 0<8*i)
    exact le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : z≤2*w))) hu
  have h₄ := Nat.mul_le_mul (Nat.pow_le_pow_left h₂ m) h₃
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc (a z^(i*m)),←Nat.pow_add] at h₄
  apply le_trans h₄
  rw [Nat.mul_mul_mul_comm,Nat.pow_add]
  exact Nat.mul_le_mul_left _ h₁

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_repeat
