import A211384Track22InterpShift

/-!
# Transfer and growth for doubled prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.binary_shift (h : Prior n) (hr : IsPrime r)
    (hk : 0<k) (hl : k<r) (ho : 2∣k) (hn : 2*r^(j+2)<n)
    (hh : 2*a (2*r^(j+2)-1)<a (2*r^(j+2))) :
    let d := (r+k)*r^j
    let e := r^(j+2)-k*(k*r^j)
    2*a e*Q 2 d < a (r^(j+2))*Q 2 (r^(j+1)) ∧
    2*a e*a (r^(j+1)) < a (r^(j+2))*a d := by
  have := odd_prime_not_even hr (by omega)
  exact h.even_shift hr twoPrime hk hl (.inr (by omega)) hn hh

theorem shift_rise (hs : 2*a y*a x<a z*a d) :
    7*a x<5*a d ∨ 7*a y<5*a z := by
  apply Classical.byContradiction
  intro he
  have hc := Nat.mul_le_mul
    (Nat.le_of_not_lt fun h' => he (.inr h'))
    (Nat.le_of_not_lt fun h' => he (.inl h'))
  rw [Nat.mul_mul_mul_comm 5,Nat.mul_mul_mul_comm 7] at hc
  rw [Nat.mul_assoc 2] at hs
  omega

theorem Prior.binary_rise (h : Prior n) (hr : IsPrime r)
    (hk : 0<k) (hl : k<r) (ho : 2∣k) (hn : 2*r^(j+2)<n)
    (hh : 2*a (2*r^(j+2)-1)<a (2*r^(j+2))) :
    let d := (r+k)*r^j
    let e := r^(j+2)-k*(k*r^j)
    (7*a (r^(j+1))<5*a d ∨ 7*a e<5*a (r^(j+2))) ∧
    (Q 2 d<Q 2 (r^(j+1)) ∨ 2*a e<a (r^(j+2))) := by
  obtain ⟨ha,hb⟩ := h.binary_shift hr hk hl ho hn hh
  refine ⟨shift_rise hb,?_⟩
  apply Or.symm
  apply Classical.or_iff_not_imp_left.mpr
  intro he
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right _ (Nat.le_of_not_lt he)))

theorem Prior.binary_square (h : Prior n) (hr : IsPrime r) (hl : 3≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    2*a (r*r-4)*Q 2 (r+2)<a (r*r)*Q 2 r ∧
    2*a (r*r-4)*a r<a (r*r)*a (r+2) := by
  simpa only [Nat.zero_add,Nat.pow_zero,Nat.mul_one,Nat.pow_one,Nat.pow_two] using
    h.binary_shift (j:=0) hr (by decide : 0<2) hl (by decide)
      (by simpa only [Nat.zero_add,Nat.pow_two] using hn) (by simpa only [Nat.zero_add,Nat.pow_two] using hh)

end A211384Rounding
#print axioms A211384Rounding.Prior.binary_shift
#print axioms A211384Rounding.shift_rise
#print axioms A211384Rounding.Prior.binary_rise
#print axioms A211384Rounding.Prior.binary_square
