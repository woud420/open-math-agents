import A211384Track22JointBounds

/-!
# A large drop between any smaller divisor and a multiple of the previous index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.joint_project (h : Peak p q (r*x)) (hr : 1<r)
    (ho : p≠2 ∨ ¬2∣r) (hx : 0<x) : Q p (q*x)≤Q p (r*x) := by
  obtain ⟨t,ht,u,he⟩ := prime_factor hr
  have hv : 0<t*u := by omega
  have hu := Nat.pos_of_mul_pos_left hv
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht' : p≠2 ∨ t≠2 := ho.imp_right fun hh he' => hh
    (by rw [he,he'];exact Nat.dvd_mul_right ..)
  have hu' : p≠2 ∨ ¬2∣u := ho.imp_right fun hh hd => hh
    (Nat.dvd_trans hd (by rw [he];exact Nat.dvd_mul_left ..))
  rw [he,Nat.mul_assoc] at h ⊢
  apply Nat.le_trans _ (h.exchange ht ht' (Nat.mul_pos hu hx))
  rw [Nat.mul_left_comm q u x]
  refine h.before.scale h.pair.left (Nat.lt_of_le_of_lt (by omega) (lt_index hq hx))
    hu hu' ?_
  rw [Nat.mul_left_comm u q x,←Nat.mul_assoc p q]
  exact Nat.mul_lt_mul_of_pos_left (lt_index ht.large (Nat.mul_pos hu hx))
    (Nat.mul_pos (by omega) (by omega))

theorem Peak.joint_fall (h : Peak p q (r*x)) (hr : 1<r)
    (ho : p≠2 ∨ ¬2∣r) (hx : 0<x) (hz : 3≤r*x)
    (hs : share p q (r*x) (a (r*x-1)+2))
    (hf : (test p q (r*x)).fits (proposal a (r*x) 1 (r*x)))
    (hd : 0<d) (ho' : p≠2 ∨ ¬2∣d) (hl : d*(r*x-1)≤q*x) :
    2*a (d*(r*x-1))<a (q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht : p*(d*(r*x-1))<p*q*(r*x) := by
    rw [Nat.mul_assoc p q]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hl
      (Nat.mul_lt_mul_of_pos_left (lt_index hr hx) (by omega))) (by omega)
  have hm := h.before.scale h.pair.left (by omega : 1<r*x-1) hd ho' ht
  have hj := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (h.joint_project hr ho hx))
    (Nat.lt_of_lt_of_le ((h.crossing hz).joint_drop hs hf) hm)
  have hh := Nat.mul_lt_mul_of_pos_right hj
    (positive (Nat.mul_pos hd (by omega : 0<r*x-1)))
  rw [quot,Nat.mul_comm 2,Nat.mul_assoc] at hh
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p (q*x))
  rw [quot]
  exact Nat.lt_of_lt_of_le hh (term_mono (Nat.mul_le_mul_left _ hl))

theorem Peak.joint_rise (h : Peak p q (r*x)) (hr : 1<r)
    (ho : p≠2 ∨ ¬2∣r) (hx : 0<x) (hz : 3≤r*x)
    (hs : share p q (r*x) (a (r*x-1)+2))
    (hf : (test p q (r*x)).fits (proposal a (r*x) 1 (r*x)))
    (hd : 0<d) (ho' : p≠2 ∨ ¬2∣d) (hl : q*x≤d*(r*x-1))
    (hu : d*(r*x-1)<q*(r*x)) : 2*a (p*(q*x))<a (p*(d*(r*x-1))) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hm := h.before.scale h.pair.left (by omega : 1<r*x-1) hd ho'
    (by rw [Nat.mul_assoc p q];exact Nat.mul_lt_mul_of_pos_left hu (by omega))
  have hj := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (h.joint_project hr ho hx))
    (Nat.lt_of_lt_of_le ((h.crossing hz).joint_drop hs hf) hm)
  rw [←quot p (q*x),←quot p (d*(r*x-1)),←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj
    (positive (Nat.mul_pos (by omega) hx))) (Nat.mul_le_mul_left _ (term_mono hl))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_project
#print axioms A211384Rounding.Peak.joint_fall
#print axioms A211384Rounding.Peak.joint_rise
