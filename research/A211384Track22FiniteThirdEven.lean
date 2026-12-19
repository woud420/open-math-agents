import A211384Track22FiniteThirdSmall

/-!
# Even moduli with two odd prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem third_even_fit (hq : IsPrime q) (hr : IsPrime r)
    (hi : 7≤q) (hj : q<r) (hl : r<2*q) :
    ∃ k m, 0<k ∧ ¬2∣k ∧ 0<m ∧ q≤m ∧ 2*r≤k*m ∧ 3*(k*m)≤q*r ∧ m≤r := by
  have ha := lane_small_prime hq (by omega)
  have hb := lane_small_prime hr (by omega)
  by_cases hh : q=7
  · subst q
    have hc : r=11 ∨ r=13 := by omega
    rcases hc with rfl|rfl
    · exact ⟨3,8,by decide⟩
    exact ⟨3,9,by decide⟩
  by_cases hh : 2*r≤3*q
  · have hc := Nat.mul_le_mul_right q (by omega : 9≤r)
    rw [Nat.mul_comm r q] at hc
    exact ⟨3,q,by omega,by decide,by omega,Nat.le_refl _,hh,by omega,by omega⟩
  have hc := Nat.mul_le_mul_right q (by omega : 15≤r)
  rw [Nat.mul_comm r q] at hc
  exact ⟨5,q,by omega,by decide,by omega,Nat.le_refl _,by omega,by omega,by omega⟩

theorem Prior.third_even_cost (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : 2<q) (hj : q<r) (hd : 2*(q*(r*x))≤3*u) (hn : u<n)
    (hl : (q≠3 ∨ r≠5) ∧ (q≠5 ∨ r≠7)) :
    a (2*(q*x))*a (2*(r*x))≤a u*a (r*x) := by
  have ha := Nat.mul_le_mul_right (r*x) (by omega : 3≤q)
  by_cases hh : 2*q≤r
  · have hb := Nat.mul_le_mul_right x hh
    rw [Nat.mul_assoc] at hb
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (term_mono (by omega)) (term_mono hb)
  have h₁ : 7≤q := by
    have h₂ := odd_prime_not_even hq (by omega)
    have h₃ := lane_small_prime hr (by omega)
    omega
  obtain ⟨k,m,hk,ho,hm,h₁,h₂,h₃,h₄⟩ := third_even_fit hq hr h₁ hj (by omega)
  have ht := Nat.mul_le_mul_right x h₁
  have hu := Nat.mul_le_mul_right x h₂
  have hv := Nat.mul_le_mul_right x h₃
  have hw := Nat.mul_le_mul_right x h₄
  rw [Nat.mul_assoc,Nat.mul_assoc k] at hu
  rw [Nat.mul_assoc,Nat.mul_assoc k,Nat.mul_assoc q] at hv
  have hz := Nat.le_mul_of_pos_right m hx
  have hh' := h.product (by decide : 0<2) hk (by omega : 1<m*x) (.inr ho) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (Nat.mul_le_mul_left 2 ht)) (term_mono hu))
    (Nat.le_trans hh' (Nat.mul_le_mul (term_mono (by omega)) (term_mono hw)))

end A211384Rounding
#print axioms A211384Rounding.third_even_fit
#print axioms A211384Rounding.Prior.third_even_cost
