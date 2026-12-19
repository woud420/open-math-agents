import A211384Track22FiniteEndThirdCover
import A211384Track22HalvingJump

/-!
# The odd prime deletions of a product of three primes
-/
namespace A211384Rounding

variable {r s t n : Nat}

theorem end_binary_fee (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hm : a (2*(r*(s*t)))=modulus (2*(r*(s*t)))) :
    Q 2 (r*(s*t)) ≤ (if r=2 then 1 else Q 2 (s*t)) * Q 2 (r*t) * Q 2 (r*s) := by
  have hr' := hr.large
  have hs' := hs.large
  have ht' := ht.large
  have hx := Nat.mul_pos (by omega : 0<r) (by omega : 0<s)
  have hy := Nat.mul_pos (by omega : 0<r) (by omega : 0<t)
  have hz := Nat.mul_pos (by omega : 0<s) (by omega : 0<t)
  have hu : 0<(if r=2 then 1 else Q 2 (s*t)) := by split;exact Nat.zero_lt_one;exact q_pos (by decide) hz
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hu (q_pos (by decide) hy)) (q_pos (by decide) hx))
  rw [reset_quotient hm]
  apply Classical.byContradiction
  intro he
  obtain ⟨d,y,hd,hn,hv,hh⟩ := factor_missing twoPrime (Nat.mul_pos (by omega) hz) he
  apply hh
  apply Nat.dvd_trans (residual_dvd ..)
  rcases fix_three_dvd hr hs ht hd ⟨y,hv⟩ with rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<d) hv,if_neg hn]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm r d] at hv
    rw [←Nat.mul_left_cancel (by omega : 0<d) hv]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [Nat.mul_comm s d,Nat.mul_left_comm r d] at hv
  rw [←Nat.mul_left_cancel (by omega : 0<d) hv]
  exact Nat.dvd_mul_left ..

theorem Prior.end_binary_overlap (h : Prior n) (hx : 1<r) (ho : ¬2∣s)
    (h₁ : 2*t≤s*r) (hn : 2*(s*r)<n) :
    Q 2 t*Q 2 r*a t≤a (2*(s*r)) := by
  have hu := h.product (by decide : 0<2) (by omega : 0<s) hx (.inr ho) hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<r))
  rw [Nat.mul_right_comm (Q 2 t),quot,Nat.mul_assoc,quot,Nat.mul_comm (a (2*t))]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁)) hu

theorem Prior.end_binary_even (h : Prior n) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤s) (hi : s<t) (hn : 2*(s*t)<n)
    (hm : a (2*(2*(s*t)))=modulus (2*(2*(s*t)))) :
    6*Q 2 (2*(s*t))≤a (2*(s*t)-1) := by
  have hd := end_binary_fee twoPrime hs ht hm
  rw [if_pos rfl,Nat.one_mul,Nat.mul_comm (Q 2 (2*t))] at hd
  refine Nat.le_trans (Nat.mul_le_mul_left _ hd) ?_
  rw [Nat.mul_comm 6]
  have hh := Nat.mul_le_mul_right t hl
  have hs' := odd_prime_not_even hs hl
  have ht' := odd_prime_not_even ht (by omega)
  by_cases hv : s≤5
  · have ha : Q 2 (2*s)*6≤a (2*t) := by
      rcases (by omega : s=3 ∨ s=5) with rfl|rfl
      · exact Nat.le_trans (by decide +kernel : Q 2 (2*3)*6≤a 10) (term_mono (by omega))
      exact Nat.le_trans (by decide +kernel : Q 2 (2*5)*6≤a 14) (term_mono (by omega))
    rw [Nat.mul_right_comm]
    have he := Nat.mul_le_mul_right (Q 2 (2*t)) ha
    rw [Nat.mul_comm (a (2*t)),quot] at he
    exact Nat.le_trans he (term_mono (by omega))
  have hv' := Nat.mul_le_mul_right t (by omega : 7≤s)
  have he := h.end_binary_overlap (by omega : 1<2*t) (by decide : ¬2∣3)
    (by omega : 2*(2*s)≤3*(2*t)) (by omega)
  have ha : 6≤a (2*s) := Nat.le_trans (by decide : 6≤a 4) (term_mono (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha) (Nat.le_trans he (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.end_binary_fee
#print axioms A211384Rounding.Prior.end_binary_overlap
#print axioms A211384Rounding.Prior.end_binary_even
