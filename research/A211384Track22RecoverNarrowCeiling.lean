import A211384Track22RecoverNarrowForce

/-!
# Rounding the shared lower endpoint up to an admissible multiple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def ceiling6 (z : ℕ) := ((Q 2 z*a (3*z)-1)/modulus (6*z)+1)*modulus (6*z)

theorem ceiling6_min (hz : 1 < z) (ht : Q 2 z*a (3*z) ≤ a (6*z)) :
    Q 2 z*a (3*z) ≤ ceiling6 z ∧ ceiling6 z ≤ a (6*z) := by
  have hm := modulus_pos (6*z)
  have hp := Nat.mul_pos (q_pos (by decide : 0 < 2) (by omega : 0 < z))
    (positive (by omega : 0 < 3*z))
  constructor
  · unfold ceiling6
    have hh := (Nat.div_lt_iff_lt_mul hm).mp
      (Nat.lt_succ_self ((Q 2 z*a (3*z)-1)/modulus (6*z)))
    rw [Nat.succ_eq_add_one] at hh
    omega
  have hi := (Nat.div_lt_iff_lt_mul hm).mpr (by
      rw [multiplier_eq (by omega)]
      omega : Q 2 z*a (3*z)-1 < multiplier (6*z) * modulus (6*z))
  unfold ceiling6
  exact (Nat.mul_le_mul_right _ hi).trans_eq (multiplier_eq (by omega))

theorem FirstTilt.shared_upper (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hx : 3 ≤ i) (hu : i ≤ 2*z) (he : ¬Earlier n) :
    ceiling6 z ≤ min (bothBounds n 2 i (Q 2 i) (3*z-i)*a (3*z))
      (bothBounds n 3 i (Q 3 i) (2*z-i)*a (2*z)) := by
  have hh := Nat.mul_le_mul_right (a (3*z)) (h.seven_return hy).1
  rw [quot,show 2*(3*z)=6*z by omega] at hh
  have hs := (ceiling6_min h.base hh).2
  have ht := (bothBounds_upper (by decide : 1 < 2) hx (le_refl (Q 2 i)) he (3*z-i)).1
  have hv := (bothBounds_upper (by decide : 1 < 3) hx (le_refl (Q 3 i)) he (2*z-i)).1
  rw [Nat.add_sub_of_le (by omega)] at ht hv
  have ht' := Nat.mul_le_mul_right (a (3*z)) ht
  have hv' := Nat.mul_le_mul_right (a (2*z)) hv
  rw [quot,show 2*(3*z)=6*z by omega] at ht'
  rw [quot,show 3*(2*z)=6*z by omega] at hv'
  exact le_min (hs.trans ht') (hs.trans hv')

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ceiling6_min
#print axioms A211384Rounding.LastFall.FirstTilt.shared_upper
