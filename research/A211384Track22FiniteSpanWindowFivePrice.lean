import A211384Track22FiniteSpanWindowFiveMove

/-!
# The price for a leading group of quadrupling quotients
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j : Nat}

theorem span_window_five_aux (hx : 0<x) (hi : x=p*i) (hk : x=s*k)
    (hs : IsPrime s) (hp : 0<p) (hh : p<s) (hs' : 5≤s) : 5≤ i := by
  have hv := (hs.coprime_of_not_dvd
    (fun he=>Nat.not_le_of_lt hh (Nat.le_of_dvd hp he))).dvd_of_dvd_mul_left
    (show s∣p*i from ⟨k,hi.symm.trans hk⟩)
  exact Nat.le_trans hs' (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<p*i)) hv)

theorem span_window_two_price (hi : 2≤ i) (hj : u≤j) (hh : 3*i≤x) (ho : j< i) :
    (3*a x*Q 4 i)*(Q 4 j*a u)≤a (2*x-1)^3 := by
  have h₁ := Nat.mul_le_mul_right (Q 4 i) (Nat.le_trans (by decide : 3≤a 2) (term_mono hi))
  rw [Nat.mul_comm (a i) (Q 4 i),quot] at h₁
  have h₂ := Nat.mul_le_mul_left (Q 4 j) (term_mono hj)
  rw [quot] at h₂
  rw [Nat.mul_right_comm 3,Nat.pow_succ',Nat.pow_two,Nat.mul_comm (a (2*x-1))
    (a (2*x-1)*_)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul
    (term_mono (by omega : x≤2*x-1)) (Nat.le_trans h₁ (term_mono (by omega))))
    (Nat.le_trans h₂ (term_mono (by omega))))

theorem span_window_three_price (hi : 0< i) (hj : 2≤j) (hk : u≤k) (hx : 0<x)
    (hh : a (4*i)*a (4*j)*a (4*k)≤a (2*x-1)^2*a i) :
    (3*a x*Q 4 i)*(Q 4 j*Q 4 k*a u)≤a (2*x-1)^3 := by
  have h₁ := Nat.mul_le_mul_left (Q 4 j) (Nat.le_trans (by decide : 3≤a 2) (term_mono hj))
  have h₂ := Nat.mul_le_mul_left (Q 4 k) (term_mono hk)
  rw [quot] at h₁ h₂
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (Q 4 i*a i)) h₁) h₂
  rw [←quot 4 i] at hh
  have h₄ := Nat.mul_le_mul (term_mono (by omega : x≤2*x-1)) (Nat.le_trans h₃ hh)
  apply Nat.le_of_mul_le_mul_right _ (positive hi)
  rw [Nat.pow_succ']
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₄ (Nat.le_of_eq (by ac_rfl)))

theorem span_window_four_price (hi : 0< i) (hj : 0<j) (hk : 2≤k) (hm : u≤m)
    (hh : a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)) ≤ a (2*x-1)^3*(a i*a j)) :
    (3*a x*Q 4 i)*(Q 4 j*(Q 4 k*Q 4 m)*a u)≤a (2*x-1)^3 := by
  have h₁ := Nat.mul_le_mul_left (Q 4 k) (Nat.le_trans (by decide : 3≤a 2) (term_mono hk))
  have h₂ := Nat.mul_le_mul_left (Q 4 m) (term_mono hm)
  rw [quot] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left (a x) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_refl (Q 4 i*a i*(Q 4 j*a j))) h₁) h₂)
  rw [←quot 4 i,←quot 4 j] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive hi) (positive hj))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ hh)

end A211384Rounding
#print axioms A211384Rounding.span_window_five_aux
#print axioms A211384Rounding.span_window_two_price
#print axioms A211384Rounding.span_window_three_price
#print axioms A211384Rounding.span_window_four_price
