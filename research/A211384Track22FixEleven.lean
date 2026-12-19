import A211384Track22FixSmall

/-!
# Two copies of a tripling quotient transferred across a low interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_over (hx : 0<x) (ht : 1000*x≤t) :
    ∃ i j, 0<i ∧ 0<j ∧ 65*t≤100*(i*x) ∧ 3*(i*x)≤2*t ∧ t≤j*x ∧ 100*(j*x)≤101*t := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<100*x) (by omega : 0<65*t)
  obtain ⟨j,hj,h₃,h₄⟩ := ceil_mul hx (by omega : 0<t)
  rw [Nat.mul_left_comm] at h₁ h₂
  exact ⟨i,j,hi,hj,h₁,by omega,h₃,by omega⟩

theorem Prior.fix_five (h : Prior n) (hx : 1<x) (ht : 1000*x≤t) (hn : 4*t<n)
    (hc : Q 2 t≤b) :
    ∃ z, 60*t≤100*z ∧ 100*z≤65*t ∧ Q 3 x^2≤b*Q 5 z := by
  obtain ⟨i,j,hi,hj,h₁,h₂,h₃,h₄⟩ := fix_over (by omega) ht
  have ha := h.scale threePrime hx hi (.inl (by decide)) (by omega)
  have hb := h.scale threePrime hx hj (.inl (by decide)) (by omega)
  let z := (64*t+99)/100
  have hz : 64*t≤100*z ∧ 100*z≤64*t+99 := by unfold z;omega
  rw [Nat.pow_two]
  exact ⟨z,by omega,by omega,Nat.le_trans (Nat.mul_le_mul hb ha)
    (tri_overlap (by omega) (by omega) h₂ h₃ (by omega) hc)⟩

theorem Prior.fix_two_three (h : Prior n) (hx : 1<x) (hy : 1<y)
    (ht : 1000*x≤t) (hk : 1000*y≤t) (hn : 22*t<n) (hc : Q 2 t≤b) :
    (Q 3 x*Q 2 y)^2≤b^2*Q 22 t := by
  obtain ⟨z,h₁,h₂,h₃⟩ := h.fix_five hx ht (by omega) hc
  let w := (3*t+3)/4
  have hw : 3*t≤4*w ∧ 4*w≤3*t+3 := by unfold w;omega
  have hs := h.straddle_three hy (by omega : w+2*y≤t) (by omega) (by omega) hc
  have ha := h.scale fivePrime (by omega : 1<z) (by decide : 0<2) (.inl (by decide)) (by omega)
  have hb := h.scale threePrime (by omega : 1<w) (by decide : 0<9) (.inl (by decide)) (by omega)
  have hh := Nat.mul_le_mul (Nat.le_trans h₃ (Nat.mul_le_mul_left b ha))
    (Nat.le_trans hs (Nat.mul_le_mul_left b hb))
  rw [←Nat.pow_two, ←Nat.mul_pow,Nat.mul_mul_mul_comm,←Nat.pow_two] at hh
  apply Nat.le_trans hh
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  have hi := Nat.mul_le_mul_left (Q 5 (2*z)) (term_mono (by omega : t≤2*z))
  rw [quot] at hi
  have hj := Nat.mul_le_mul_left (Q 3 (9*w)) (Nat.le_trans hi (term_mono (by omega : 5*(2*z)≤9*w)))
  rw [quot] at hj
  rw [Nat.mul_comm (Q 5 (2*z)),Nat.mul_assoc,quot]
  exact Nat.le_trans hj (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.fix_over
#print axioms A211384Rounding.Prior.fix_five
#print axioms A211384Rounding.Prior.fix_two_three
