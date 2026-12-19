import A211384Track22HalvingFirst
import A211384Track22InterpShiftTwentyNine

/-!
# A large enough quotient on the odd side of every binary pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.halving_row (h : Prior n) (hk : 0<k) (ho : ¬2∣k)
    (hd : 1<d) (hz : 1<z) (hn : q*z<n)
    (hl : k*(z+(d-1))≤q*z) (ha : a (p*q)*a d≤a (k*d)) : a (p*q)≤Q q z := by
  obtain ⟨m,hm,h₁,h₂⟩ := ceil_mul (by omega : 0<d) (by omega : 0<z)
  have hv := Nat.le_trans (Nat.mul_le_mul_left k (show m*d≤z+(d-1) by omega)) hl
  have hh := h.row hk hm hd (.inl ho) (Nat.lt_of_le_of_lt hv hn)
  have ht := Nat.le_of_mul_le_mul_right (Nat.le_trans ha (Nat.le_of_eq (quot k d).symm))
    (positive (by omega : 0<d))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans ht hh) (term_mono h₁))
    (by rw [quot];exact term_mono hv)

theorem halving_nine_fit (ho : ¬2∣q) (hq : 13≤q) (hz : 26≤z) :
    ∃ k, 0<k ∧ ¬2∣k ∧ 3*(2*q)≤k*9 ∧ k*(z+8)≤q*z := by
  let k := 2*((q+1)/3)+1
  have hh : 0<k ∧ ¬2∣k ∧ 3*(2*q)≤k*9 ∧ 34*k≤26*q := by
    by_cases hg : q<17
    · have hv : q=13 ∨ q=15 := by omega
      rcases hv with rfl|rfl <;> decide
    unfold k;omega
  have ht := Nat.mul_le_mul (show k≤q by omega) (Nat.le_refl (z-26))
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm k 26,Nat.mul_comm q 26] at ht
  have ha := Nat.mul_le_mul_left k hz
  have hb := Nat.mul_le_mul_left q hz
  rw [Nat.mul_comm _ 26] at ha hb
  exact ⟨k,hh.1,hh.2.1,hh.2.2.1,by rw [Nat.mul_add,Nat.mul_comm k 8];omega⟩

set_option maxRecDepth 15000 in
theorem Prior.halving_nine (h : Prior n) (hq : IsPrime q) (hl : 7≤q)
    (hz : 26≤z) (hn : q*z<n) : a (2*q)≤Q q z := by
  have hb := Nat.mul_le_mul_left q hz
  rw [Nat.mul_comm q 26] at hb
  by_cases hi : q<13
  · have ho := odd_prime_not_even hq (by omega)
    have h₃ := hq.factors 3
    have he : q=7 ∨ q=11 := by
      by_cases hh : q=9
      · subst q;have := h₃ (by decide);omega
      omega
    rcases he with rfl|rfl
    · exact h.halving_row (by decide : 0<5) (by decide) (by decide : 1<9)
        (by omega) hn (by omega) (by decide +kernel)
    exact h.halving_row (by decide : 0<7) (by decide) (by decide : 1<9)
      (by omega) hn (by omega) (by decide +kernel)
  obtain ⟨k,hk,ho,ha,hb'⟩ := halving_nine_fit (odd_prime_not_even hq (by omega)) (by omega : 13≤q) hz
  apply h.halving_row hk ho (by decide : 1<9) (by omega) hn hb'
  have hv := Nat.mul_le_mul_right (a (2*q)) (h.shift_twentyNine (by omega : 24≤2*q) (by omega))
  rw [quot] at hv
  rw [Nat.mul_comm (a (2*q))]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : a 9≤29))
    (Nat.le_trans hv (term_mono ha))

end A211384Rounding
#print axioms A211384Rounding.Prior.halving_row
#print axioms A211384Rounding.halving_nine_fit
#print axioms A211384Rounding.Prior.halving_nine
