import A211384Track22WideFlat

/-!
# Comparing the two earlier increases without any support restriction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem wide_cross_le (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (hf : Q q (r*x)=Q q (r*(s*x))) :
    Q p (q*x)≤Q p (r*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hh := lt_index hr.large (by omega : 0<x)
  have hv := lt_index hs.large (by omega : 0<r*x)
  rw [Nat.mul_left_comm r s] at h hf
  have ht := h.symm.chain hs ho' (by omega)
  have hu := wide_swap (by omega : 0<r*x) (by omega : 0<q)
    (by omega : Q q (p*(r*x))=Q q (r*x))
  have hn := Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hy := h.before p r (q*x) ⟨h.pair.left,hr,ho⟩
    (by have := lt_index hq (by omega : 0<x);omega)
    (by rw [Nat.mul_assoc,Nat.mul_left_comm r q,←Nat.mul_assoc];exact hn)
  rwa [Nat.mul_left_comm r q,hu] at hy

theorem wide_cross_upper (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : r≠s) (he : Q p (s*x)=Q p (r*(s*x))) :
    Q r (p*x)≤Q r (s*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := lt_index hp (by omega : 0<x)
  have ht := lt_index hs.large (by omega : 0<x)
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<p) (by have := h.base;omega : 0<r*(s*x)))
  have hh := h.before r s (p*x) ⟨hr,hs,by omega⟩ (by omega) (by
    rw [show r*s*(p*x)=p*(r*(s*x)) by ac_rfl, Nat.mul_assoc p q,Nat.mul_left_comm p q]
    exact hn)
  rw [Nat.mul_left_comm s p,wide_swap (by omega) (by omega : 0<p) he.symm] at hh
  exact hh

theorem wide_increase (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : r≠s) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (he : Q p (s*x)=Q p (r*(s*x))) (hf : Q q (r*x)=Q q (r*(s*x))) :
    Q p (q*x)*Q r x≤Q p (r*x)*Q r x ∧
      Q p (r*x)*Q r x≤Q r (s*x)*Q p x := by
  refine ⟨Nat.mul_le_mul_right _ (wide_cross_le h hr hs hx ho ho' hf),?_⟩
  rw [ratio_swap (by omega : 0<x)]
  exact Nat.mul_le_mul_right _ (wide_cross_upper h hr hs hx hi he)

end A211384Rounding
#print axioms A211384Rounding.wide_cross_le
#print axioms A211384Rounding.wide_cross_upper
#print axioms A211384Rounding.wide_increase
