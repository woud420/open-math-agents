import A211384Track22ActualUsual

/-!
# An interval before the first failure at the tripling scale
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.after_three (h : FirstTilt n z (3*z) (3*z))
    (hb : z < b) (hu : 2*b ≤ 3*z) :
    Q 3 b ≤ Q 3 (3*z) := by
  obtain ⟨hn,_⟩ := h.square_three
  have hz := h.base
  apply Nat.le_of_not_gt
  intro hd
  have hs : a n * a b < a (3*z) * a (3*b) := by
    have he := Nat.mul_lt_mul_of_pos_right hd (positive (by omega : 0 < 3*z))
    rw [quot,show 3*(3*z)=n by omega] at he
    have hh := Nat.mul_lt_mul_of_pos_right he (positive (by omega : 0 < b))
    rwa [Nat.mul_comm (Q _ _),Nat.mul_assoc,quot] at hh
  have hf : 3*z * (3*b) < (n+1)*b := by
    rw [←Nat.mul_assoc,show 3*z*3=n by omega,Nat.add_mul,Nat.one_mul]
    omega
  exact hb.not_ge (h.last _ _ _ ⟨by omega,hu,le_rfl,hf,hs⟩)

theorem FirstTilt.twin_three (h : FirstTilt n z (3*z) (3*z)) :
    Q 3 (z+1) ≤ Q 3 (3*z) ∧ Q 3 (3*z) < Q 3 z ∧
      Q 3 z ≤ Q 3 (2*z) ∧ Q 3 z ≤ Q 3 (3*z-1) := by
  have hz := h.base
  obtain ⟨hn,hd,hh,_⟩ := h.square_three
  exact ⟨h.after_three (by omega) (by omega),hd,
    h.ternary_pre hz le_rfl (by omega),hh⟩

theorem FirstTilt.width_three (h : FirstTilt n z (3*z) (3*z)) :
    a n - a (n-3) + (Q 3 z - Q 3 (3*z)) * a (3*z) ≤
      Q 3 z * (a (3*z) - a (3*z-1)) := by
  have hz := h.base
  obtain ⟨hn,hd,hh,_⟩ := h.square_three
  have hi := Nat.mul_le_mul_right (a (3*z-1)) hh
  rw [quot,show 3*(3*z-1)=n-3 by omega] at hi
  have he := quot 3 (3*z)
  rw [show 3*(3*z)=n by omega] at he
  have hl := term_mono (Nat.sub_le n 3)
  rw [Nat.sub_mul,Nat.mul_sub]
  have := Nat.mul_le_mul_right (a (3*z)) hd.le
  omega

theorem FirstTilt.range_three (h : FirstTilt n z (3*z) (3*z)) :
    a n - a (n-3) ≤ (K 3 z - (Q 3 z - Q 3 (3*z))) * a (3*z) := by
  have hz := h.base
  have hi := step_le (by omega : 3 ≤ 3*z)
  have ht := h.width_three.trans
    (Nat.mul_le_mul_left _ (by omega : a (3*z) - a (3*z-1) ≤ modulus (3*z)))
  rw [←pitch (by decide : 1 < 3) (by omega), Nat.mul_left_comm,quot] at ht
  rw [Nat.sub_mul]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.after_three
#print axioms A211384Rounding.LastFall.FirstTilt.twin_three
#print axioms A211384Rounding.LastFall.FirstTilt.width_three
#print axioms A211384Rounding.LastFall.FirstTilt.range_three
