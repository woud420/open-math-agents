import A211384Track22BendSingle

/-!
# Sharing the loss across both sides without a base modulus bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem share_cost (hv : 0<v) (ht : t≤d)
    (hs : d*(x*v+u*y)≤(d-t)*(u*v)) :
    t*((u+x)*(v+y))≤d*(u*v) := by
  have hx : t*x≤(d-t)*u := by
    apply Nat.le_of_mul_le_mul_right _ hv
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul ht (Nat.le_add_right _ _)) hs
  have hy := Nat.mul_le_mul_right y hx
  rw [Nat.mul_assoc,Nat.mul_assoc] at hy
  rw [Nat.sub_mul] at hy hs
  have ht₁ := Nat.mul_le_mul_right (u*y) ht
  have ht₂ := Nat.mul_le_mul_right (u*v) ht
  have ht₃ := Nat.mul_le_mul_right (x*v) ht
  rw [Nat.add_mul,Nat.mul_add u,Nat.mul_add x,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at hs
  omega

def burden (p z b : Nat) := interior p z + K p z*b

def share (p q z b : Nat) :=
  G p q z*(burden p z b*a (q*(z-1))+a (p*(z-1))*burden q z b) ≤
    (G p q z-T p q z)*(a (p*(z-1))*a (q*(z-1)))

theorem burden_eq (hp : 1<p) (z b : Nat) :
    a (p*(z-1))+burden p z b=a (p*z-1)+K p z*b := by
  have hh := term_mono (by rw [Nat.mul_sub,Nat.mul_one];omega : p*(z-1)≤p*z-1)
  unfold burden interior
  omega

theorem Crossing.share_low (h : Crossing p q z) (hb : a (z-1)≤b)
    (hs : share p q z b) :
    (test p q z).cost b<(test p q z).left*b := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hv := positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1))
  have ht : T p q z≤G p q z := Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  have hh := share_cost hv ht hs
  rw [burden_eq hp,burden_eq hq,←quot p (z-1),←quot q (z-1),
    Nat.mul_mul_mul_comm (Q p (z-1)),←Nat.mul_assoc _ (a (z-1)),
    ←Nat.mul_assoc (G ..)] at hh
  refine Nat.lt_of_le_of_lt hh (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) ?_)
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right
      (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)))) h.gpos)
    (Nat.lt_of_lt_of_le (positive (by omega : 0<z-1)) hb)

end A211384Rounding
#print axioms A211384Rounding.share_cost
#print axioms A211384Rounding.burden_eq
#print axioms A211384Rounding.Crossing.share_low
