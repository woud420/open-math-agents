import A211384Track22WideProduct

/-!
# Regrouping the multipliers across two flat deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem wide_merge_value (hx : 0<x) (he : Q p (s*x)=Q p (r*(s*x)))
    (hf : Q q (r*x)=Q q (r*(s*x))) (hs : 0<s) :
    value (p*s) (q*r) x=Q p (r*(s*x))*Q q (r*(s*x))*value r s x := by
  rw [value_symm r s x,value,value,q_mul hs hx,Nat.mul_assoc q r,←quot q (r*x),he,hf]
  ac_rfl

theorem wide_equal_peak (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : r≠s) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (he : Q p (s*x)=Q p (r*(s*x))) (hf : Q q (r*x)=Q q (r*(s*x)))
    (hu : a (r*(s*x))*a (p*q*x) ≤ a (p*(r*x))*a (q*(s*x))) : Peak r s (p*q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hl := Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left x
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)))
  apply h.alternate ⟨hr,hs,by omega⟩ hl (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p*q*x))
  rw [wide_cancel_product h hr hs hx ho ho' he hf,value,←quot q (r*(s*x)),
    ←Nat.mul_assoc (Q p (r*(s*x))),Nat.mul_assoc _ (a (r*(s*x)))]
  exact Nat.mul_le_mul_left _ hu

theorem wide_merge_drop (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (he : Q p (s*x)=Q p (r*(s*x))) (hf : Q q (r*x)=Q q (r*(s*x)))
    (ht : Q r (s*x)=Q r x) :
    Prior (p*s*(q*r)*x) ∧ Q (p*s) (q*r*x)<Q (p*s) x := by
  have hq := h.pair.right.large
  have ht' := hr.large
  have hh : p*s*(q*r)*x=p*q*(r*(s*x)) := by ac_rfl
  refine ⟨hh.symm ▸ h.before,?_⟩
  apply (value_top (Nat.mul_pos (by omega : 0<q) (by omega : 0<r)) (by omega : 0<x)).mpr
  have hv : value r s x=a (r*(s*x)) := by rw [value,←ht,quot]
  rw [hh,wide_merge_value (by omega) he hf (by have := hs.large;omega),hv,Nat.mul_assoc (Q p (r*(s*x))),quot]
  exact (value_top (by omega) (by have := h.base;omega)).mp h.loss

end A211384Rounding
#print axioms A211384Rounding.wide_merge_value
#print axioms A211384Rounding.wide_equal_peak
#print axioms A211384Rounding.wide_merge_drop
