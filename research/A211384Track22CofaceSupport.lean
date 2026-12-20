import A211384Track22CofaceWindow

/-!
# The remaining modulus after two deletions must pay for a large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_pair_mul (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    C r s x*L r s x=modulus (r*(s*x)) := by
  rw [C,Nat.div_mul_cancel (pair_mod hr hs hx),Nat.mul_assoc]

theorem face_window_small (hr : 3≤r) (hs : r≤s) (hx : s≤x) :
    faceShift r x<r*(s*x) := by
  have h := (face_shift_room hr hs hx).2.2.2
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<s-2))
    (Nat.le_mul_of_pos_left _ (by omega : 0<r-2))) h

theorem Prior.face_cost (h : Prior n) (hr : 3≤r) (hs : r≤s) (hx : s≤x)
    (ho : ¬2∣r) (hn : r*(s*x)≤n) :
    modulus (r*(s*x))*G r s x*a x≤
    a (r*(s*x)-1)*(C r s x*a (faceShift r x)) := by
  rw [←face_pair_mul (by omega : 1<r) (by omega : 1<s) (by omega : 0<x),Nat.mul_assoc,
    Nat.mul_assoc,Nat.mul_left_comm (a ..)]
  exact Nat.mul_le_mul_left _ (by rw [←Nat.mul_assoc]; exact h.face_window hr hs hx ho hn)

theorem Prior.face_surge (h : Prior n) (hr : 3≤r) (hs : r≤s) (hx : s≤x)
    (ho : ¬2∣r) (hn : r*(s*x)≤n)
    (hh : a (r*(s*x)-1)^2<modulus (r*(s*x))) :
    a (r*(s*x)-1)*(G r s x*a x)<C r s x*a (faceShift r x) := by
  have hp := q_pos (show 0<r by omega) (show 0<x by omega)
  have hh' := Nat.mul_lt_mul_of_pos_right hh (Nat.gcd_pos_of_pos_left (Q s x) hp)
  have hd := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh'
    (positive (show 0<x by omega))) (h.face_cost hr hs hx ho hn)
  rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc] at hd
  exact Nat.lt_of_mul_lt_mul_left hd

end A211384Rounding
#print axioms A211384Rounding.face_pair_mul
#print axioms A211384Rounding.face_window_small
#print axioms A211384Rounding.Prior.face_cost
#print axioms A211384Rounding.Prior.face_surge
