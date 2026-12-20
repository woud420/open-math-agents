import A211384Track22OriginRungTop
import A211384Track22JointProject

/-!
# Comparing the first deletion with the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_split_bound (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : 1<r) (hp : 3≤p) (hq : 3≤q) (hl : p≤r) :
    a (r*x-1)^2*a (p*q*x)<3*multiplier (p*q*(r*x))^2*modulus (p*q*(r*x)) := by
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have ht := Nat.lt_of_lt_of_le (h.rung_grow hz hs hf hh)
    (Nat.mul_le_mul_left _ (Nat.le_trans (h.interp_half (by omega) hp)
      (Nat.mul_le_mul_left _ (term_mono (show (r*x+1)/2≤r*x-1 by omega)))))
  rw [Nat.pow_succ _ 2,←Nat.mul_assoc _ (Q ..)] at ht
  have hu := Nat.lt_of_mul_lt_mul_right ht
  have ha := h.symm.joint_project hr (.inl (by omega)) hx
  have hv := Nat.mul_le_mul ha (term_mono (Nat.mul_le_mul_right x hl))
  rw [quot,quot,←Nat.mul_assoc,Nat.mul_comm q p] at hv
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu
    (positive (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) hx)))
  apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
  rw [Nat.mul_assoc,quot,←Nat.mul_assoc p q,Nat.pow_two (multiplier ..),
    ←Nat.mul_assoc 3 (multiplier ..) (multiplier ..)]
  exact Nat.le_of_eq (by
    rw [←multiplier_eq (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
      (by omega : 0<r*x))]
    ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_split_bound
