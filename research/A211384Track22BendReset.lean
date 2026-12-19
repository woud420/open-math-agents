import A211384Track22BendFail

/-!
# A single reset cannot escape the lower endpoint test without a large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem twice_prev (hp : 1<p) (hz : 3≤z) (hn : a (p*z)≠modulus (p*z)) :
    a (p*z)≤2*a (p*z-1) := by
  have hh := before_pitch hp hz hn
  rw [pitch hp (by omega)] at hh
  have := lt_index hp (by omega : 0<z)
  have := step_le (by omega : 3≤p*z)
  omega

theorem Crossing.left_reset (h : Crossing p q z)
    (hp : a (p*z)=modulus (p*z)) (hq : a (q*z)≠modulus (q*z))
    (hl : (test p q z).cost b<(test p q z).left*b)
    (hu : K p z*b≤a (p*z-1)) : False := by
  have hh := Nat.mul_le_mul_right b
    (Nat.le_trans h.reserve (Nat.mul_le_mul_right _
      (top_bound h.hp h.hq h.hz h.drop)))
  rw [reset_quotient hp,Nat.mul_assoc (K p z),quot,Nat.mul_assoc (T ..),
    Nat.mul_right_comm (K p z)] at hh
  have ht := Nat.mul_le_mul_left (K p z*b) (twice_prev h.hq h.hz hq)
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at ht
  have ha : K p z*b*a (q*z) ≤ envelope (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) b := by
    apply Nat.le_trans ht
    exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.not_le_of_lt hl (Nat.le_trans hh (Nat.mul_le_mul_left _ ha))

theorem Crossing.right_reset (h : Crossing p q z)
    (hp : a (p*z)≠modulus (p*z)) (hq : a (q*z)=modulus (q*z))
    (hl : (test p q z).cost b<(test p q z).left*b)
    (hu : K q z*b≤a (q*z-1)) : False := by
  have hh := Nat.mul_le_mul_right b
    (Nat.le_trans h.reserve (Nat.mul_le_mul_right _
      (top_bound h.hp h.hq h.hz h.drop)))
  rw [reset_quotient hq,Nat.mul_comm (Q p z),Nat.mul_assoc (K q z),quot,
    Nat.mul_assoc (T ..),Nat.mul_right_comm (K q z)] at hh
  have ht := Nat.mul_le_mul_left (K q z*b) (twice_prev h.hp h.hz hp)
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at ht
  have ha : K q z*b*a (p*z) ≤ envelope (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) b := by
    apply Nat.le_trans ht
    rw [envelope,Nat.mul_comm (_+_)]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.not_le_of_lt hl (Nat.le_trans hh (Nat.mul_le_mul_left _ ha))

theorem Crossing.share_small (h : Crossing p q z) (hs : share p q z b) :
    K p z*b≤a (p*z-1) ∧ K q z*b≤a (q*z-1) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have he := Nat.le_of_mul_le_mul_left (Nat.le_trans hs
    (Nat.mul_le_mul_right _ (Nat.sub_le ..))) h.gpos
  have hu := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ _) he)
    (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1)))
  have hv := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) he)
    (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<z-1)))
  have := burden_eq hp z b
  have := burden_eq hq z b
  unfold burden at *
  omega

end A211384Rounding
#print axioms A211384Rounding.twice_prev
#print axioms A211384Rounding.Crossing.left_reset
#print axioms A211384Rounding.Crossing.right_reset
#print axioms A211384Rounding.Crossing.share_small
