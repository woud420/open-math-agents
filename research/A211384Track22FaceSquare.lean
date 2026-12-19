import A211384Track22FaceSupport

/-!
# Moving both primes into the multipliers at the original product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem face_squared_value (hx : 0<x) (hr : 0<r) (hs : 0<s)
    (hb : Q s (r*(r*x))=Q s (r*x))
    (hd : Q r (s*(s*x))=Q r (s*x)) (he : Q r (s*x)=Q r x) :
    value r s (r*(s*x))=value (r*r) (s*s) x := by
  have hh : Q r (r*(s*x))=Q r (r*x) := by
    apply Nat.eq_of_mul_eq_mul_right (q_pos hs (Nat.mul_pos hr hx))
    rw [Nat.mul_left_comm r s,ratio_swap (Nat.mul_pos hr hx),hb,Nat.mul_comm]
  rw [value,value,hh,Nat.mul_left_comm s r,←quot r (s*(s*x)),hd,he,←Nat.mul_assoc s s,
    q_mul hr hx,Nat.mul_assoc (Q r (r*x))]

theorem FaceCase.square_value (k : FaceCase r s r s x) (h : Peak r s (r*(s*x))) :
    value r s (r*(s*x))=value (r*r) (s*s) x := by
  have hr := k.left.large
  have hs := k.right.large
  have hx := k.positive
  have hl := k.lt
  have hz := h.base
  have hm := lt_index hr (by omega : 0<r*(s*x))
  have hn := lt_index hs (by omega : 0<r*(r*(s*x)))
  rw [Nat.mul_left_comm s r,←Nat.mul_assoc r s (r*(s*x))] at hn
  have hh := lt_index hr (Nat.mul_pos (by omega : 0<s) (by omega : 0<r*(s*x)))
  rw [←Nat.mul_assoc r s (r*(s*x))] at hh
  have he := (k.base.tie h.before k.left k.right (by omega) hx (by omega)).2.2
  have hf := (k.first.tie h.before k.left k.right (by omega)
    (Nat.lt_trans hx (lt_index hr (by omega))) (by rwa [Nat.mul_left_comm s r])).2.2
  have hg := (k.second.tie h.before k.left k.right (by omega)
    (Nat.lt_trans hx (lt_index hs (by omega))) (by rwa [Nat.mul_left_comm r s])).2.2
  exact face_squared_value (by omega) (by omega) (by omega) hf.2 hg.1 he.1

theorem FaceCase.square_drop (k : FaceCase r s r s x) (h : Peak r s (r*(s*x))) :
    Prior (r*r*(s*s)*x) ∧ Q (r*r) (s*s*x)<Q (r*r) x := by
  have hr := k.left.large
  have hs := k.right.large
  have hx := k.positive
  have hh : r*r*(s*s)*x=r*s*(r*(s*x)) := by ac_rfl
  refine ⟨hh.symm ▸ h.before,?_⟩
  apply (value_top (Nat.mul_pos (by omega : 0<s) (by omega : 0<s)) (by omega : 0<x)).mpr
  rw [hh,←k.square_value h]
  exact (value_top (by omega) (by have := h.base;omega)).mp h.loss

theorem FaceCase.square_offset (f : FaceCase r s r s x) (h : Peak r s (r*(s*x)))
    (hk : 1<k) (hd : 1<d) (ht : t=k*x+1) (hr : 6*k*t≤r*r) (hs : 4*k*(d*t)≤s*s) :
    Q k d*a x<a t := by
  obtain ⟨hh,hl⟩ := f.square_drop h
  exact hh.offset_upper f.positive hk hd ht hr hs (Nat.le_of_lt hl)

end A211384Rounding
#print axioms A211384Rounding.face_squared_value
#print axioms A211384Rounding.FaceCase.square_value
#print axioms A211384Rounding.FaceCase.square_drop
#print axioms A211384Rounding.FaceCase.square_offset
