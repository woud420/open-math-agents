import A211384Track22Strict

/-!
# A first nonincrease cannot reset a side with only one other prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem FirstWeak.symm (h : FirstWeak p q z) : FirstWeak q p z := by
  have hp := h.pair.left.large
  have hz := h.base
  refine ⟨⟨h.pair.right,h.pair.left,h.pair.odd.symm⟩,hz,?_,?_,?_⟩
  · rw [Nat.mul_comm q p];exact h.large
  · rw [Nat.mul_comm q p];exact h.before
  have ht := Nat.mul_le_mul_right (a (q*z)) h.weak
  rw [quot,←value] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<z)))
  rw [quot,←value,value_symm,Nat.mul_left_comm q p]
  exact ht

theorem FirstWeak.side (h : FirstWeak p q (r*x)) (hr : IsPrime r) (hx : 1<x)
    (hc : cover p r (r*x)) : a (p*(r*x))≠modulus (p*(r*x)) := by
  intro hm
  have hp := h.pair.left.large
  have hz := h.base
  have h₁ := lt_index h.pair.right.large
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r*x))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc p q] at h₁
  have hd := covered_reset h.pair.left hr (by omega) hc hm
  by_cases he : p=r
  · subst r
    have hpos := q_pos (by omega : 0<p) (by omega : 0<x)
    rw [residual,Nat.gcd_eq_left (Nat.dvd_refl _),Nat.div_self hpos] at hd
    have hv := Nat.eq_one_of_dvd_one hd
    have hh := lt_index hp (by omega : 0<p*x)
    have hg := gap (Nat.le_of_lt hh)
    have he := quot p (p*x)
    rw [hv,Nat.one_mul] at he
    omega
  have hl := residual_strict (p:=p) (r:=r) ⟨h.pair.left,hr,by omega⟩ hx h.before
    (by rw [Nat.mul_assoc p r];exact h₁)
  have hv := residual_mul (Q p x) (Q r x)
  have hpos := q_pos (by omega : 0<p) (by omega : 0<x)
  have hr' : 0<residual (Q p x) (Q r x) :=
    Nat.pos_of_mul_pos_right (by omega : 0<residual (Q p x) (Q r x)*Nat.gcd (Q p x) (Q r x))
  exact Nat.not_le_of_lt hl (Nat.le_of_dvd hr' hd)

theorem FirstWeak.powers (h : FirstWeak p q (r^(k+2))) (hr : IsPrime r) :
    a (p*r^(k+2))≠modulus (p*r^(k+2)) ∧ a (q*r^(k+2))≠modulus (q*r^(k+2)) := by
  have hp := hr.power_cover p (k+2)
  have hq := hr.power_cover q (k+2)
  rw [Nat.pow_succ'] at hp hq h ⊢
  have hx : 1<r^(k+1) := by
    rw [Nat.pow_succ']
    have hh := hr.large
    exact Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  exact ⟨h.side hr hx hp,h.symm.side hr hx hq⟩

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.symm
#print axioms A211384Rounding.FirstWeak.side
#print axioms A211384Rounding.FirstWeak.powers
