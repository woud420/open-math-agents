import A211384Track22SpanPower

/-!
# Two short intervals of growth below a jump at a prime times a prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.power_rise (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hx : 1<x) (hc : cover r r x) (hn : t*(r*x)<n) (he : Q t (r*x)=Q t x)
    (hh : 2*a (t*(r*x)-1)<a (t*(r*x))) (hd : u*d=r*x-1) (hl : x<d)
    (ho : t≠2 ∨ ¬2∣u) :
    2*a (r*x-1)*a x<a (r*x)*a d ∧ Q t d<Q t x := by
  have hv := h.power_transfer ht hx hr.large hn he hh (by omega) hd ho
  have hs := Nat.mul_lt_mul_of_pos_left hl (by have := ht.large;omega : 0<t)
  have h₁ := term_mono (Nat.le_of_lt hs)
  rw [←quot t x,←quot t d] at h₁
  have h₂ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv (positive (by omega : 0<x)))
    (by rw [Nat.mul_assoc (a (r*x))];exact Nat.mul_le_mul_left _ h₁)
  rw [Nat.mul_right_comm _ (Q t d),←Nat.mul_assoc (a (r*x)),Nat.mul_right_comm (a (r*x))] at h₂
  refine ⟨Nat.lt_of_mul_lt_mul_right h₂,?_⟩
  have h₃ := lt_index hr.large (by omega : 0<x)
  have h₄ := power_margin hr hx hc
  have h₅ := term_mono (by omega : x≤r*x-1)
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_right _ (by omega : a (r*x)≤2*a (r*x-1))))

theorem Prior.power_span (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hx : 1<x) (hc : cover r r x) (hn : t*(r*x)<n) (he : Q t (r*x)=Q t x)
    (hh : 2*a (t*(r*x)-1)<a (t*(r*x))) (hd : u*d=r*x-1) (hl : x<d)
    (ho : t≠2 ∨ ¬2∣u) :
    (r-1)*2*a x<r*a d ∧ Q t d<Q t x := by
  obtain ⟨hv,hw⟩ := h.power_rise hr ht hx hc hn he hh hd hl ho
  refine ⟨?_,hw⟩
  have hh' := hr.large
  have hp := Nat.le_mul_of_pos_left (a (r*x-1)) (by omega : 0<r)
  have h₁ := lt_index hh' (by omega : 0<x)
  have h₂ : r-1≤Q (r-1) x := by
    have := quotient_spacing (by omega : 0<x) (by decide : 0<1) (by omega : 1≤r-1)
    have := q_pos (by decide : 0<1) (by omega : 0<x)
    omega
  have h₃ := Nat.mul_le_mul_right (a x) h₂
  rw [quot] at h₃
  have h₄ := Nat.le_trans h₃ (term_mono (by rw [Nat.sub_mul,Nat.one_mul];omega : (r-1)*x≤r*x-1))
  have h₅ := Nat.mul_le_mul_left (r-1) (power_margin hr hx hc)
  rw [Nat.mul_add,Nat.sub_mul (r) 1 (a (r*x-1)),Nat.one_mul] at h₅
  have h₆ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv (by omega : 0<r-1))
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right (a d) (by omega : (r-1)*a (r*x)≤r*a (r*x-1)))
  rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_right_comm _ (a (r*x-1)),
    Nat.mul_right_comm r] at h₆
  exact Nat.lt_of_mul_lt_mul_right h₆

end A211384Rounding
#print axioms A211384Rounding.Prior.power_rise
#print axioms A211384Rounding.Prior.power_span
