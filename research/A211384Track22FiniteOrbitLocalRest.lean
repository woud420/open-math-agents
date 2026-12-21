import A211384Track22FiniteOrbitLocalAfter

/-!
# After removing one deletion the remaining greedy multipliers still cover many powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_rest (h : Peak p q z) (hi : 2≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hz : w<z) (hw : 8*i*(z-w)≤w)
    (hx : x∣z) (hy : 2^m*(q*x+3*(i*w))≤q*z+i*w)
    (ha : a w^2≤a z) (hm : 2≤ i*m)
    (he : a (q*z)=modulus (q*z)) :
    a w^(i*m-2)*Nat.gcd (a (q*x)) (a z)≤trimFuel q z x := by
  have h₀ := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  have hw' := positive (by omega : 0<w)
  have hz' := positive (by omega : 0<z)
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have h₁ := h.orbit_local_after hi hp hq hz hw hx hy
  have h₂ := Nat.pow_le_pow_left ha (i*m-1)
  rw [←Nat.pow_mul,show 2*(i*m-1)=i*m+(i*m-2) by omega,Nat.pow_add] at h₂
  have h₃ := Nat.mul_le_mul_right (a z) h₂
  rw [←Nat.pow_succ,show (i*m-1).succ=i*m by omega] at h₃
  have h₄ := le_trans (Nat.mul_le_mul_right _ h₃) h₁
  rw [Nat.mul_right_comm _ (a z)] at h₄
  have h₅ := Nat.le_of_mul_le_mul_right h₄ hz'
  rw [Nat.mul_assoc] at h₅
  exact le_trans (Nat.le_of_mul_le_mul_left h₅ (Nat.pow_pos hw')) (Nat.le_of_dvd
    (trim_fuel_pos hq') (trim_fuel_div h.pair.right (by omega) hx he))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_rest
