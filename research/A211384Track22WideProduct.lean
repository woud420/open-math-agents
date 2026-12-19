import A211384Track22WideChain

/-!
# A cross-product bound from maximality at the opposite pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem wide_cancel_product (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (he : Q p (s*x)=Q p (r*(s*x))) (hf : Q q (r*x)=Q q (r*(s*x))) :
    value r s (p*q*x)*a (p*q*x) =
      Q p (r*(s*x))*Q q (r*(s*x))*(a (p*(r*x))*a (q*(s*x))) := by
  have ht := h.chain hr ho (Nat.lt_trans hx (lt_index hs.large (by omega)))
  have hu := h.symm
  rw [Nat.mul_left_comm r s] at hu
  have hv := hu.chain hs ho' (Nat.lt_trans hx (lt_index hr.large (by omega)))
  rw [Nat.mul_left_comm s r] at hv
  have hh : Q p (q*(s*x))=Q p (r*(s*x)) := by omega
  have hi : Q q (p*(r*x))=Q q (r*(s*x)) := by omega
  rw [face_cross,Nat.mul_comm p q,Nat.mul_assoc q p (r*x),Nat.mul_comm q p,
    Nat.mul_assoc p q (s*x),←quot q (p*(r*x)),←quot p (q*(s*x)),hh,hi]
  ac_rfl

theorem wide_best (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : r≠s) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (he : Q p (s*x)=Q p (r*(s*x))) (hf : Q q (r*x)=Q q (r*(s*x))) :
    a (p*(r*x))*a (q*(s*x)) ≤ a (r*(s*x))*a (p*q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have hl := Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left x
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)))
  have hh := Nat.mul_le_mul_right (a (p*q*x)) (h.best r s (p*q*x)
    ⟨hr,hs,by omega⟩ hl (by ac_rfl))
  rw [wide_cancel_product h hr hs hx ho ho' he hf,value,←quot q (r*(s*x)),
    ←Nat.mul_assoc (Q p (r*(s*x))),Nat.mul_assoc _ (a (r*(s*x)))] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.mul_pos (q_pos (by omega) (by omega))
    (q_pos (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.wide_cancel_product
#print axioms A211384Rounding.wide_best
