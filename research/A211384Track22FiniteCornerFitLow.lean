import A211384Track22FiniteCornerTripleFit

/-!
# Short comparisons for small odd least prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_fit_low (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (h : 3≤p) (hl : p<7) (hi : p<r) (hj : r<s) (hk : s<t) :
    ∃ j k, 0<j ∧ 0<k ∧ (¬2∣j ∨ ¬2∣k) ∧ p*r≤j*s ∧ p*r≤k*t ∧
      20*(j*k)≤11*(p*r) := by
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

end A211384Rounding
#print axioms A211384Rounding.corner_fit_low
