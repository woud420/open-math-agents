import A211384Track22FaceSquare

/-!
# Combining the prime directions when the two sides meet at a smaller base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem grouped_product (hx : 0<x)
    (he : Q r (s*x)=Q r x)
    (hu : Q s (r*(p*x))=Q s (p*x)) (hv : Q r (s*(q*x))=Q r (q*x)) :
    Q s x*Q r x*value p q (r*(s*x))=Q s (p*x)*Q r (q*x)*value (p*r) (q*s) x := by
  have he' : value p q (r*(s*x))*a (r*(s*x))=a (p*(r*(s*x)))*a (q*(r*(s*x))) := by
    rw [value,Nat.mul_right_comm,quot]
  have ht : value (p*r) (q*s) x*a x=a (p*r*x)*a (q*s*x) := by
    rw [value,Nat.mul_right_comm,quot]
  have hpq : a (p*(r*(s*x)))*a (q*(r*(s*x)))=
      Q s (p*x)*Q r (q*x)*(a (p*r*x)*a (q*s*x)) := by
    rw [Nat.mul_mul_mul_comm (Q s (p*x)),Nat.mul_assoc p r,Nat.mul_assoc q s,
      Nat.mul_left_comm p r x,Nat.mul_left_comm q s x,←hu,←hv,quot,quot]
    ac_rfl
  have hsx : a (r*(s*x))=Q s x*Q r x*a x := by
    rw [Nat.mul_comm (Q s x),Nat.mul_assoc,quot,←he,quot]
  rw [hpq,←ht,hsx,Nat.mul_left_comm (value ..)] at he'
  exact Nat.eq_of_mul_eq_mul_right (positive hx) (by
    rw [←Nat.mul_assoc,←Nat.mul_assoc (Q s (p*x)*Q r (q*x))] at he'
    exact he' :
    Q s x*Q r x*value p q (r*(s*x))*a x=Q s (p*x)*Q r (q*x)*value (p*r) (q*s) x*a x)

theorem grouped_value (hp : 0<p) (hq : 0<q) (hx : 0<x) (hr : 0<r) (hs : 0<s)
    (he : Q r (s*x)=Q r x)
    (hu : Q s (r*(p*x))=Q s (p*x)) (hv : Q r (s*(q*x))=Q r (q*x)) :
    value p q (r*(s*x))=value (p*r) (q*s) x ↔
      Q s (p*x)*Q r (q*x)=Q s x*Q r x := by
  have hh := grouped_product hx he hu hv
  constructor
  · intro hi
    rw [hi] at hh
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (q_pos (Nat.mul_pos hp hr) hx)
      (positive (Nat.mul_pos (Nat.mul_pos hq hs) hx))) hh.symm
  intro hi
  rw [hi] at hh
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (q_pos hs hx) (q_pos hr hx)) hh

end A211384Rounding
#print axioms A211384Rounding.grouped_product
#print axioms A211384Rounding.grouped_value
