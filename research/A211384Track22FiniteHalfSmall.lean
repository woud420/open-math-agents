import A211384Track22FiniteHalfLarge

/-!
# A comparison at half the index for least prime three or five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem half_fit_low (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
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

theorem Prior.half_small (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (ha : 3≤p) (hl : p<7) (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : p*(r*(s*(t*x)))≤2*w) (hn : 2*w<n) :
    a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x)))≤
      a (w)*a (w)*a (s*(t*x)) := by
  obtain ⟨j,k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := half_fit_low hp hr hs ht ha hl hi hj hk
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
    (Nat.le_trans hb (Nat.mul_le_mul_right _ (term_mono (by omega : j*(k*(s*(t*x)))≤w))))
  have he := Nat.mul_le_mul (term_mono (by omega : p*(s*(t*x))≤w)) hc
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.half_fit_low
#print axioms A211384Rounding.Prior.half_small
