import A211384Track22CofaceTwice
import A211384Track22OriginTall

/-!
# A bound at every odd prime deletion of a tall side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.pair_double (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 0<x) (hn : p*(r*x)≤n) :
    a (p*x)*a (r*x)≤a (p*(r*x)-1)*a (2*x) := by
  obtain ⟨u,v,hu,hv,hw,hi,hj,hl⟩ := pair_twice hp hr ho hne
  exact h.face_shift hn hu hv hw (show 1<2*x by omega)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x hi)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x hj)
    (by rw [←Nat.mul_assoc v,←Nat.mul_assoc u,←Nat.mul_assoc p]
        exact Nat.mul_lt_mul_of_pos_right hl hx)

theorem Prior.pair_tall (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 0<x) (hn : p*(r*x)≤n)
    (ha : TallJump p (r*x)) :
    a (r*x-1)*a (p*x)<7*K p (r*x)*a (2*x) := by
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr.large) hx
  have hh := Nat.mul_le_mul_left (a (r*x-1)) (h.pair_double hp hr ho hne hx hn)
  have ht := Nat.mul_lt_mul_of_pos_right ha (positive (show 0<2*x by omega))
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at hh
  rw [←pitch hp.large hz,←Nat.mul_assoc 7,Nat.mul_right_comm (7*_)] at ht
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hh ht)

end A211384Rounding
#print axioms A211384Rounding.Prior.pair_double
#print axioms A211384Rounding.Prior.pair_tall
