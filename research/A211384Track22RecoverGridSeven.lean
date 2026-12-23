import A211384Track22RecoverGridJoint

/-!
# A joint test for every short interval at the seven endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.seven_joint (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hp : q.Prime) (hq : 540 ≤ q) (hk : 0 < k) (hl : 3*k ≤ q) :
    (a (2*z+k)-a (2*z))*a (7*q-6*k) +
      (dropAt z (7*q)*a z + Q 2 (7*q)*(a z-a (z-k)))*a (7*q) +
      (a n-a (n-1))*a (z-k) ≤ a (2*z)*(a (7*q)-a (7*q-6*k)) := by
  obtain ⟨hu,hv,_⟩ := h.shrink_seven hy hp hq
  refine h.three_intervals hy (by omega) (by omega) (by omega) (by omega) ?_
  rw [(h.binary hy).1,Nat.mul_sub,Nat.mul_sub (2*(7*q))]
  have hh := Nat.mul_lt_mul_of_pos_right hv hk
  have ht := Nat.mul_lt_mul_of_pos_left (show k < z by omega) (show 0 < 2*(7*q) by omega)
  rw [show (2*z+k)*(7*q)=2*(7*q)*z+7*q*k by ring,
    show (2*z+k)*(6*k)=3*(4*z*k)+6*(k*k) by ring,show 2*(7*q)*k=2*(7*q*k) by ring]
  rw [show 2*(7*q)*k=2*(7*q*k) by ring] at ht
  omega

theorem FirstTilt.seven_block (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hp : q.Prime) (hq : 540 ≤ q) (hk : 0 < k) (hl : 3*k ≤ q)
    (he : ¬Earlier n) :
    accumulated (fee n) (2*z) k*a (7*q-6*k) +
      (dropAt z (7*q)*a z + Q 2 (7*q)*accumulated (fee n) (z-k) k)*a (7*q) +
      (a n-a (n-1))*a (z-k) ≤ a (2*z)*accumulated modulus (7*q-6*k) (6*k) := by
  obtain ⟨hu,hv,_⟩ := h.shrink_seven hy hp hq
  have hh := h.seven_joint hy hp hq hk hl
  have h₁ := prefix_fee he (2*z) k
  have h₂ := prefix_fee he (z-k) k
  have h₃ := prefix_greedy (by omega : 2 ≤ 7*q-6*k) (6*k)
  rw [Nat.sub_add_cancel (by omega)] at h₂
  rw [Nat.sub_add_cancel (by omega)] at h₃
  refine le_trans ?_ (hh.trans (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))) _

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.seven_joint
#print axioms A211384Rounding.LastFall.FirstTilt.seven_block
