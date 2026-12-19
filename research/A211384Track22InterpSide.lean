import A211384Track22InterpPair
import A211384Track22SpanBlock

/-!
# Bounding the loss by the relative increase under an arbitrary pair of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.edge_value (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    Q p z*a (q*z-1) < Q p (q*z)*a (q*z) := by
  rw [quot,←Nat.mul_assoc p q]
  apply Nat.lt_of_mul_lt_mul_left (a:=G p q z)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h.joint_half)
  rw [show 2*T p q z*(Q p z*a (q*z-1))=T p q z*(Q p z*(2*a (q*z-1))) by ac_rfl]
  exact Nat.lt_of_lt_of_le (h.edge hb hs hf) (Nat.mul_le_mul_left _ h.previous_bound)

theorem interp_side_aux {U R Y X : Nat} (he : U*Y<R*X) (ha : k*X≤v*(R*Y))
    (hk : 0<k) : k*U<v*R^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=Y)
  rw [Nat.mul_assoc k,Nat.pow_two,show v*(R*R)*Y=R*(v*(R*Y)) by ac_rfl]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left he hk)
    (by rw [Nat.mul_left_comm k];exact Nat.mul_le_mul_left _ ha)

theorem interp_side_jump (hr : 1<r) (hs : 1<s) (hx : 1<x)
    (hd : 0<d) (h₁ : Q r x ^ 2 * a d ≤ a (r*(s*x)-1))
    (h₂ : a (s*x)^2 ≤ a (2*(r*(s*x)))*a d) :
    G r s x ^ 2 * a (r*(s*x)) ≤ H r s x ^ 2 * (Q 2 (r*(s*x))*a (r*(s*x)-1)) := by
  have hy := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) (by omega : 0<x))
  have hi := Nat.mul_le_mul h₁ h₂
  rw [Nat.mul_right_comm,←Nat.mul_pow,←Nat.mul_assoc (a (r*(s*x)-1))] at hi
  have hh := Nat.le_of_mul_le_mul_right hi (positive hd)
  have ht : G r s x*a (r*(s*x))=H r s x*(Q r x*a (s*x)) := by
    rw [←quot r (s*x),←delete_quot hr hs hx,←Nat.mul_assoc (G ..),
      ←Nat.mul_assoc (G ..),Nat.mul_comm (G ..) (deleted ..),
      G,deleted,residual_mul]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (positive hy)
  rw [Nat.mul_assoc (G .. ^ 2),←Nat.pow_two,←Nat.mul_pow,ht,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  rw [←quot 2 (r*(s*x))]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Crossing.edge_value
#print axioms A211384Rounding.interp_side_aux
#print axioms A211384Rounding.interp_side_jump
