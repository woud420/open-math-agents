import A211384Track22FiniteCofaceTrim
import A211384Track22CofaceTallDeleted

/-!
# A necessary lower bound on what remains after one exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_free (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 0<x) (hn : p*(r*x)≤n)
    (ha : TallJump p (r*x)) :
    a (r*x-1)*cofaceFree p (r*x) x*G p r x<7*K p (r*x)*Q 2 x := by
  have he := h.pair_tall hp hr ho hne hx hn ha
  rw [←quot p x,←quot 2 x,←Nat.mul_assoc,←Nat.mul_assoc (7*_)] at he
  rw [coface_free_eq (Nat.zero_lt_of_lt hp.large) hx,Nat.mul_assoc,G,residual_mul]
  exact Nat.lt_of_mul_lt_mul_right he

theorem Prior.tall_trim (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 0<x) (hn : p*(r*x)≤n)
    (ha : TallJump p (r*x)) (he : a (p*(r*x))=modulus (p*(r*x))) :
    a (r*x-1)*G p r x<7*faceTrim p (r*x) x*Q 2 x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr.large) hx
  have ht := h.tall_free hp hr ho hne hx hn ha
  have hh : K p (r*x)=Q p (r*x) := by rw [K,Q,he]
  rw [hh,←face_trim_mul hp' hz (Nat.dvd_mul_left x r),Nat.mul_right_comm (a ..),
    ←Nat.mul_assoc 7,Nat.mul_right_comm (7*_)] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_free
#print axioms A211384Rounding.Prior.tall_trim
