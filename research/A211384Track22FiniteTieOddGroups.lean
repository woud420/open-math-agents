import A211384Track22FiniteTieOddWindow

/-!
# Four-factor moduli with a small least factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_fit_low (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (h : 3≤p) (hl : p<7) (hi : p<r) (hj : r<s) (hk : s<t) :
    ∃ j k, 0<j ∧ 0<k ∧ (¬2∣j ∨ ¬2∣k) ∧ p*r≤j*s ∧ p*r≤k*t ∧
      2*(j*k)≤p*r := by
  have h₂ := lane_small_prime hs (by omega)
  have h₃ := lane_small_prime ht (by omega)
  have h₅ := lane_small_prime hr (by omega)
  by_cases ha : p=3
  · subst p
    by_cases he : r=5
    · subst r
      exact ⟨3,2,by decide,by decide,.inl (by decide),by omega,by omega,by omega⟩
    exact ⟨3,3,by decide,by decide,.inl (by decide),by omega,by omega,by omega⟩
  have h₆ := lane_small_prime hp (by omega)
  have he : p=5 := by omega
  subst p
  by_cases he' : r=7
  · subst r
    exact ⟨4,3,by decide,by decide,.inr (by decide),by omega,by omega,by omega⟩
  exact ⟨5,5,by decide,by decide,.inl (by decide),by omega,by omega,by omega⟩

theorem Prior.tie_small (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (ha : 3≤p) (hl : p<7) (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : p*(r*(s*(t*x)))≤42*y) (hn : 42*y<n) :
    a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x)))≤
      a (21*y)*a (10*y)*a (s*(t*x)) := by
  obtain ⟨j,k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := tie_fit_low hp hr hs ht ha hl hi hj hk
  have hv := lane_small_prime hr (by omega)
  have hu := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  have h₇ := Nat.mul_le_mul_right (s*(t*x)) h₆
  have h₈ := Nat.mul_le_mul_right (t*x) h₄
  have h₉ := Nat.mul_le_mul_right (s*x) h₅
  have h₁₀ := Nat.mul_le_mul_right (p*(s*(t*x))) (by omega : 5≤r)
  simp only [Nat.mul_assoc] at h₇ h₈ h₉
  rw [Nat.mul_left_comm t s] at h₉
  rw [Nat.mul_left_comm r p] at h₁₀
  have hb := h.product h₁ h₂ (by omega : 1<s*(t*x)) h₃ (by omega)
  have hc := Nat.le_trans (Nat.mul_le_mul (term_mono h₈) (term_mono h₉))
    (Nat.le_trans hb (Nat.mul_le_mul_right _ (term_mono (by omega : j*(k*(s*(t*x)))≤21*y))))
  have he := Nat.mul_le_mul (term_mono (by omega : p*(s*(t*x))≤10*y)) hc
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tie_even (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : 2<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : 2*(r*(s*(t*x)))≤42*y) (hn : 42*y<n) :
    a (2*(s*(t*x)))*a (2*(r*(t*x)))*a (2*(r*(s*x)))≤
      a (14*y)*a (10*y)*a (s*(t*x)) := by
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := Nat.mul_le_mul_right (s*(t*x)) (by omega : 3≤r)
  have h₄ := Nat.mul_le_mul_right (r*(t*x)) (by omega : 5≤s)
  rw [Nat.mul_left_comm s r] at h₄
  have ha := Nat.mul_le_mul (term_mono (by omega : 2*(s*(t*x))≤14*y))
    (term_mono (by omega : 2*(r*(t*x))≤10*y))
  by_cases he : 2*r≤t
  · have hb := Nat.mul_le_mul_right (s*x) he
    rw [Nat.mul_assoc,Nat.mul_left_comm t s] at hb
    exact Nat.mul_le_mul ha (term_mono hb)
  have h₅ := lane_small_prime hr (by omega : 3<r)
  have hu := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  by_cases hl : r=7
  · subst r
    have h₆ := Nat.mul_le_mul_right (t*x) (by omega : 11≤s)
    have h₇ := Nat.mul_le_mul_right x (by omega : 13≤t)
    have h₈ := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right x (Nat.le_of_lt hk))
    have h₉ := h.product (by decide : 0<2) (by decide : 0<3)
      (by omega : 1<7*(t*x)) (.inr (by decide)) (by omega)
    have hu' := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(7*(t*x))≤2*(7*(t*x))))
      (term_mono (by omega : 2*(7*(s*x))≤3*(7*(t*x))))) (Nat.le_trans h₉
        (Nat.mul_le_mul (term_mono (by omega : 2*(3*(7*(t*x)))≤14*y))
          (term_mono (by omega : 7*(t*x)≤s*(t*x)))))
    have hv := Nat.mul_le_mul (term_mono (by omega : 2*(s*(t*x))≤10*y)) hu'
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))
  have h₆ := Nat.mul_le_mul_right (s*(t*x)) (by omega : 11≤r)
  have h₇ := Nat.mul_le_mul_right (t*x) (by omega : 2*r≤2*s)
  have h₈ := Nat.mul_le_mul_right (s*x) (by omega : 2*r≤3*t)
  rw [Nat.mul_assoc,Nat.mul_assoc 2] at h₇
  rw [Nat.mul_assoc,Nat.mul_assoc 3,Nat.mul_left_comm t s] at h₈
  have h₉ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<s*(t*x)) (.inr (by decide)) (by omega)
  have hh := Nat.le_trans (Nat.mul_le_mul (term_mono h₇) (term_mono h₈))
    (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(3*(s*(t*x)))≤14*y))))
  have hv := Nat.mul_le_mul (term_mono (by omega : 2*(s*(t*x))≤10*y)) hh
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.tie_fit_low
#print axioms A211384Rounding.Prior.tie_small
#print axioms A211384Rounding.Prior.tie_even
