import A211384Track22WideBase

/-!
# Flatness and support of the common factor on a preferred base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem wide_support (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : r≠s) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (he : Q p (s*x)=Q p (r*(s*x))) (hf : Q q (r*x)=Q q (r*(s*x)))
    (ha : a (r*(s*x))=modulus (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x))) :
    Q r (s*x)=Q r x ∧ Q p (q*x)=Q p x ∧ Q p (r*x)=Q p x ∧
      Peak r s (p*q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := hr.large
  have hw := hs.large
  have hz := h.base
  have hl := lt_index (Nat.lt_of_lt_of_le hp (Nat.le_mul_of_pos_right p (by omega : 0<q)))
    (by omega : 0<r*(s*x))
  have hh : Face r s x := by
    have ht := pair_mod hv hw (by omega : 0<x)
    rw [Nat.mul_assoc] at ht
    rw [Face,ha]
    exact Nat.dvd_antisymm (offset_cover_pair hr hs (all_or_extra hr hs (by omega) hc)) ht
  have ht := (hh.tie h.before hr hs hi hx hl).2.2.1
  have hu := wide_increase h hr hs hx hi ho ho' he hf
  have hi' := q_pos (by omega : 0<r) (by omega : 0<x)
  have h₀ := hu.2
  rw [ht,Nat.mul_comm (Q r x)] at h₀
  have h₁ := Nat.le_of_mul_le_mul_right h₀ hi'
  have h₂ := Nat.le_of_mul_le_mul_right hu.1 hi'
  have h₃ := lt_index hw (by omega : 0<x)
  have h₄ := lt_index hv (by omega : 0<s*x)
  have h₅ := h.before p q x h.pair hx (Nat.mul_lt_mul_of_pos_left (by omega)
    (Nat.mul_pos (by omega) (by omega)))
  have h₆ := h.before q s x ⟨h.pair.right,hs,ho'⟩ hx (by
    rw [Nat.mul_assoc,Nat.mul_assoc p q]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h₄ (by omega)) (lt_index hp
      (Nat.mul_pos (by omega) (by omega))))
  refine ⟨ht,by omega,by omega,wide_equal_peak h hr hs hx hi ho ho' he hf ?_⟩
  rw [←quot p (r*x),←quot q (s*x),←quot r (s*x),ht,
    Nat.mul_assoc p q x,←quot p (q*x),show Q p (q*x)=Q p x by omega,
    show Q p (r*x)=Q p x by omega,←quot r x,←quot q x]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left
    (Q p x*(Q r x*a x)) (Nat.mul_le_mul_right (a (s*x)) h₆))

end A211384Rounding
#print axioms A211384Rounding.wide_support
