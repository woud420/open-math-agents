import A211384Track22FaceTop

/-!
# Canceling three exact equalities below a maximal first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem face_product (he : Q r (s*x)=Q r x) :
    a (r*(s*x))*a x=a (r*x)*a (s*x) := by
  rw [←quot r (s*x),he,Nat.mul_right_comm,quot]

theorem face_row (hx : 0<x) (hr : 0<r) (hs : 0<s)
    (he : Q r (s*x)=Q r x) (hf : Q r (s*(p*x))=Q r (p*x)) :
    Q p (r*(s*x))*Q p x=Q p (r*x)*Q p (s*x) := by
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (positive (Nat.mul_pos hr (Nat.mul_pos hs hx))) (positive hx))
  rw [Nat.mul_mul_mul_comm,quot,quot,face_product he,Nat.mul_mul_mul_comm,quot,quot,
    Nat.mul_left_comm p r,Nat.mul_left_comm p s,face_product hf,Nat.mul_left_comm r p,
    Nat.mul_left_comm s p]

theorem face_value (hx : 0<x) (hr : 0<r) (hs : 0<s)
    (he : Q r (s*x)=Q r x) (hf : Q r (s*(p*x))=Q r (p*x))
    (hg : Q r (s*(q*x))=Q r (q*x)) :
    value p q (r*(s*x))*value p q x=value p q (r*x)*value p q (s*x) := by
  unfold value
  rw [Nat.mul_mul_mul_comm,face_row hx hr hs he hf,Nat.mul_left_comm q r,
    Nat.mul_left_comm q s,face_product hg,Nat.mul_left_comm r q,Nat.mul_left_comm s q,
    Nat.mul_mul_mul_comm]

end A211384Rounding
#print axioms A211384Rounding.face_product
#print axioms A211384Rounding.face_row
#print axioms A211384Rounding.face_value
