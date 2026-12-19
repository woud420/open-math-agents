import A211384Track22BendBoth

/-!
# At least half of G is already taken up by the rounded top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.joint_half (h : Crossing p q z) : G p q z≤2*T p q z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have ht : 0<T p q z := by
    apply Nat.lt_of_lt_of_le _ (top_bound hp hq hz h.drop)
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [top_value hp hq hz]
    exact positive (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hd : C p q z∣T p q z := Nat.dvd_mul_left ..
  have hk := Nat.pos_of_dvd_of_pos hd ht
  have hv := Nat.le_of_dvd ht hd
  have he : G p q z-1<T p q z+C p q z :=
    (after_spec (u:=G p q z-1) hk).1
  omega

theorem Crossing.joint_budget (h : Crossing p q z) (hs : share p q z b) :
    2*(burden p z b*a (q*(z-1))+a (p*(z-1))*burden q z b)≤
      a (p*(z-1))*a (q*(z-1)) := by
  apply Nat.le_of_mul_le_mul_left _ h.gpos
  rw [Nat.mul_left_comm (G ..) 2]
  have hd : 2*(G p q z-T p q z)≤G p q z := by have := h.joint_half;omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ hs)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hd)

theorem Crossing.joint_narrow (h : Crossing p q z) (hs : share p q z b) :
    2*burden p z b<a (p*(z-1)) := by
  have hp := h.hp
  have hz := h.hz
  have hq := h.hq
  have ha := positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<z-1))
  have hv : 0<interior q z := by
    have := lt_index hq (by omega : 0<z)
    have hl : q*(z-1)<q*z-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
    have := gap (Nat.le_of_lt hl)
    unfold interior
    omega
  have hi : 0<a (p*(z-1))*burden q z b := Nat.mul_pos ha (by unfold burden;omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (q*(z-1)))
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_add_of_pos_right hi) (by decide : 0<2)) (h.joint_budget hs)

theorem Crossing.joint_close (h : Crossing p q z) (hs : share p q z b) :
    2*(a (p*z-1)+K p z*b)<3*a (p*(z-1)) := by
  have := h.joint_narrow hs
  have := burden_eq h.hp z b
  omega

theorem Crossing.joint_drop (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z)) :
    2*Q p z<Q p (z-1) := by
  have hh := h.joint_narrow hs
  have he := reset_quotient (h.triple_reset hs hf).2.2.1
  unfold burden at hh
  rw [←he,←quot p (z-1),Nat.mul_add (Q p z)] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.mul_assoc]
  omega

end A211384Rounding
#print axioms A211384Rounding.Crossing.joint_half
#print axioms A211384Rounding.Crossing.joint_budget
#print axioms A211384Rounding.Crossing.joint_narrow
#print axioms A211384Rounding.Crossing.joint_close
#print axioms A211384Rounding.Crossing.joint_drop
