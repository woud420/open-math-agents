import A211384Track22BendLarge

/-!
# Both side jumps are large in the simultaneous reset case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem share_product_side (hv : 0<v) (hg : 0<d)
    (hs : d*((x+b)*v+u*y)≤(d-t)*(u*v)) :
    d*(b*(v+y))≤(d-t)*(u*v) := by
  have h₁ := Nat.le_of_mul_le_mul_left (Nat.le_trans hs
    (Nat.mul_le_mul_right _ (Nat.sub_le ..))) hg
  rw [Nat.add_mul] at h₁ hs
  have h₂ := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_add_left (b*v) (x*v)) (Nat.le_trans (Nat.le_add_right _ _) h₁)) hv
  apply Nat.le_trans _ hs
  rw [Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_left ..)
    (Nat.mul_le_mul_right _ h₂))

theorem Crossing.paired (h : Crossing p q z) (hs : share p q z b) :
    G p q z*((K q z*b)*a (p*z-1))≤
      (G p q z-T p q z)*(a (p*(z-1))*a (q*(z-1))) := by
  have hp := h.hp
  have hz := h.hz
  have hv := positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<z-1))
  have he : a (p*(z-1))+interior p z=a (p*z-1) := by
    have := term_mono (by rw [Nat.mul_sub,Nat.mul_one];omega : p*(z-1)≤p*z-1)
    unfold interior
    omega
  rw [←he,Nat.mul_comm (a (p*(z-1))) (a (q*(z-1)))]
  apply share_product_side hv h.gpos
  rw [Nat.mul_comm (a (q*(z-1))) (a (p*(z-1))),Nat.add_comm,
    Nat.mul_comm (a (q*(z-1))),Nat.mul_comm _ (a (p*(z-1)))]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)) hs
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem Crossing.side_four (h : Crossing p q z) (hs : share p q z b)
    (hq : a (q*z)=modulus (q*z)) (hb : a (z-1)≤b) :
    4*a (p*z-1)<a (p*z) := by
  have hh := h.paired hs
  rw [←reset_quotient hq] at hh
  have ht : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self ..) (by have := h.gpos;omega : G p q z-1<G p q z)
  have hu := Nat.mul_le_mul_left (G p q z) hh
  rw [Nat.mul_left_comm (G ..) (_-_) _] at hu
  have hl := Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_left h.other_product (by omega))
  have hv := four_times (G p q z-T p q z) (T p q z)
  rw [Nat.sub_add_cancel (by omega)] at hv
  have ha := Nat.mul_lt_mul_of_pos_left hl (by decide : 0<4)
  rw [←Nat.mul_assoc 4 (G p q z-T p q z),←Nat.mul_assoc (4*(G p q z-T p q z)),
    Nat.mul_assoc 4 (G p q z-T p q z)] at ha
  have he := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right _ hv)
  rw [Nat.mul_left_comm 4,Nat.mul_left_comm 4, Nat.mul_assoc (G p q z)] at he
  have hx := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left he)
  apply Nat.lt_of_mul_lt_mul_left (a:=Q q z*b)
  rw [←quot p z]
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (Nat.lt_of_lt_of_le hx ?_)
  · ac_rfl
  refine Nat.le_trans (Nat.mul_le_mul_left _ hb) (Nat.le_of_eq ?_)
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.share_product_side
#print axioms A211384Rounding.Crossing.paired
#print axioms A211384Rounding.Crossing.side_four
