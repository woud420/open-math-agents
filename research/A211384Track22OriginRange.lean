import A211384Track22InterpExtraThreshold
import A211384Track22OffsetLLift

/-!
# An explicit product bound for odd primes from the base four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem odd_origin_fit (hq : 7≤q) :
    ∃ i, 0<i ∧ ¬2∣i ∧ q≤4*i ∧ 7*i≤3*q := by
  by_cases ht : q≤12
  · exact ⟨3,by decide,by decide,by omega,by omega⟩
  obtain ⟨i,hi,ho,hl,hu⟩ := offset_odd_ceil (by omega : 0<q) (by decide : 0<4)
  exact ⟨i,hi,ho,by omega,by omega⟩

theorem Prior.odd_origin_product (h : Prior n) (hq : 7≤q) (hz : 26≤z) (hn : q*z<n) :
    2*(a q*a (z-1))≤a (q*z-1) := by
  obtain ⟨i,hi,ho,hl,hu⟩ := odd_origin_fit hq
  obtain ⟨j,hj,hl',hu'⟩ := ceil_mul (by decide : 0<4) (by omega : 0<z-1)
  have h₁ := Nat.mul_le_mul hu (by omega : j*4≤z+2)
  rw [Nat.mul_assoc,Nat.mul_assoc 3,Nat.mul_add q] at h₁
  have h₂ := Nat.mul_le_mul_left q hz
  rw [Nat.mul_comm q 26] at h₂
  have h₃ := Nat.mul_le_mul (by omega : 2≤i) (by omega : 25≤j*4)
  have h₄ : 2*(i*(j*4))≤q*z-1 := by omega
  have h₅ := h.product hi hj (by decide : 1<4) (.inl ho) (by omega)
  have h₆ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : q≤i*4))
    (term_mono hl')) h₅
  have h₇ := Nat.mul_le_mul_right (a (i*(j*4)))
    (h.shift_twelve (by omega : 29≤i*(j*4)) (by omega))
  rw [quot] at h₇
  rw [show a 4=6 by decide,Nat.mul_comm _ 6] at h₆
  have := term_mono h₄
  omega

theorem Prior.odd_origin_full (h : Prior n) (hq : IsPrime q) (hl : 3≤q)
    (hz : 26≤z) (hn : q*z<n) : 2*(a q*a (z-1))≤a (q*z-1) := by
  by_cases hh : 7≤q
  · exact h.odd_origin_product hh hz hn
  have ho := odd_prime_not_even hq hl
  have ht := Nat.mul_le_mul_right z hl
  have hv := Nat.mul_le_mul_right (a (z-1))
    (h.shift_twentyNine (by omega : 24≤z-1) (by omega))
  rw [quot] at hv
  have ha : 2*a q≤29 := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : q≤5)))
    (by decide)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ha) (Nat.le_trans hv (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.odd_origin_fit
#print axioms A211384Rounding.Prior.odd_origin_product
#print axioms A211384Rounding.Prior.odd_origin_full
