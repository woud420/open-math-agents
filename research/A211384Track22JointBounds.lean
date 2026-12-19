import A211384Track22JointHalf

/-!
# Sharper constants for the simultaneous jumps and a separation criterion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem joint_eighth (hd : d≤t) :
    8*(d*d*t)≤(d+t)^3 := by
  have hh := Nat.mul_le_mul_right d (four_times d t)
  have he := Nat.mul_le_mul_left ((d+t)*(d+t)) (show 2*d≤d+t by omega)
  rw [Nat.mul_left_comm ((d+t)*(d+t)) 2] at he
  rw [Nat.pow_succ,Nat.pow_two]
  apply Nat.le_trans _ he
  rw [show 8*(d*d*t)=2*(4*(d*t)*d) by rw [show 8=2*4 by decide];ac_rfl]
  omega

theorem Crossing.joint_thirtytwo (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z)) :
    32*a (z-1)<a z := by
  obtain ⟨_,_,hp,hq⟩ := h.triple_reset hs hf
  have ht : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self ..) (by have := h.gpos;omega : G p q z-1<G p q z)
  have hh := joint_eighth (show G p q z-T p q z≤T p q z by have := h.joint_half;omega)
  rw [Nat.sub_add_cancel (by omega),←Nat.pow_two] at hh
  have hi := Nat.mul_lt_mul_of_pos_left (h.joint hp hq hs) (by decide : 0<8)
  rw [←Nat.mul_assoc 8,←Nat.mul_assoc 8,←Nat.mul_assoc 8,show 8*4=32 by decide,
    Nat.mul_comm 32,Nat.mul_assoc] at hi
  have he := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hh))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_self_le_mul_self (by omega))) he

theorem Crossing.joint_separated (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (hq : IsPrime q) (hl : p<q) : p*z<q*(z-1) := by
  have hz := h.hz
  have hj := (h.all_large hs hf).2.1
  have hv := h.swap.joint_close (share_swap hs)
  apply Nat.lt_of_not_ge
  intro he
  have := term_mono he
  have hi := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<z)
  have := term_mono (by omega : p*z≤q*z-1)
  have he' : q*(z-1)=p*z ∨ q*(z-1)≤p*z-1 := by omega
  rcases he' with he'|he'
  · have hd : z∣q := by
      have hd := Nat.dvd_sub (Nat.dvd_mul_left z q)
        (show z∣q*(z-1) by rw [he'];exact Nat.dvd_mul_left ..)
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_sub_self (Nat.le_mul_of_pos_right _ (by omega))] at hd
      exact hd
    have := (hq.factors z hd).resolve_left (by omega)
    subst q
    have := prime_step hq hz
    have := h.joint_thirtytwo hs hf
    have := positive (by omega : 0<z-1)
    omega
  have := term_mono he'
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_eighth
#print axioms A211384Rounding.Crossing.joint_thirtytwo
#print axioms A211384Rounding.Crossing.joint_separated
