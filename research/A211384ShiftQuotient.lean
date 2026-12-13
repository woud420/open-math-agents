import A211384ShiftInterval

/-!
# Windows at divisors of p²−1

For every q dividing p−1 with q^1601 ≤ p, either the normalized square
term H beats p^(2D), or every width between cp and c(p+1) beats p^D a(p),
where c = (p−1)/q. The analogous statement holds for q dividing p+1.
-/

namespace A211384Shift
open Filter SuperGrowth
open OMA.S_oeis_a211384

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

theorem lower_window (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c : ℕ, q^1601 ≤ p → p-1 = q*c →
      (p^D*a p)^2 < a (c*(p+1)) ∨ p^D*a p < a (c*(p+1)) - a (c*p) := by
  filter_upwards [polynomial_interval D,eventually_ge_atTop 3] with p h hp q c hq hc
  have h₀ : 0 < q*c := by omega
  have h₂ := Nat.pos_of_mul_pos_right h₀
  have h₃ : p ≤ 2*q*c := by rw [mul_assoc]; omega
  have h₄ : q*(c*(p+1))+1 = p^2 := by
    rw [← mul_assoc,← hc,Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    have : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have h₅ : c*(p+1) < p^2 := by have := Nat.le_mul_of_pos_left (c*(p+1)) h₂; omega
  have h₆ : p^2 ≤ q*(c*(p+1)+1) := by rw [mul_add,mul_one]; omega
  have hw := h _ _ _ h₂ hq h₆ h₅ h₃
  rwa [show c*(p+1)-c=c*p by rw [mul_add,mul_one,Nat.add_sub_cancel]] at hw

theorem upper_window (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c : ℕ, 2 ≤ q → q^1601 ≤ p → p+1 = q*c →
      (p^D*a p)^2 < a (c*p) ∨ p^D*a p < a (c*p) - a (c*(p-1)) := by
  filter_upwards [polynomial_interval D,eventually_ge_atTop 3] with p h hp q c hq' hq hc
  have h₀ : 0 < q*c := by omega
  have h₂ := Nat.pos_of_mul_pos_right h₀
  have h₃ : p ≤ 2*q*c := by rw [mul_assoc]; omega
  have h₄ : c < p := by have := Nat.mul_le_mul_right c hq'; omega
  have h₅ : c*p < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h₄ (by omega)
  have h₆ : p^2 ≤ q*(c*p+1) := by rw [mul_add,← mul_assoc,← hc,add_mul,sq]; omega
  have hw := h _ _ _ h₂ hq h₆ h₅ h₃
  rwa [Nat.mul_sub,mul_one]

theorem multiplier (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ H : ℕ, a (p^2) = a p * (a (p-1)*H+1) → H ≤ p^(2*D) →
      (∀ q c : ℕ, q^1601 ≤ p → p-1 = q*c →
        p^D*a p < a (c*(p+1)) - a (c*p)) ∧
      (∀ q c : ℕ, 2 ≤ q → q^1601 ≤ p → p+1 = q*c →
        p^D*a p < a (c*p) - a (c*(p-1))) := by
  filter_upwards [lower_window D,upper_window D,eventually_ge_atTop 3] with p hl hu hp H ha hH
  have h₀ := increasing (show p-1 < p by omega)
  have h₁ : a (p^2) ≤ (p^D*a p)^2 := by
    rw [ha,mul_pow,mul_comm ((p^D)^2),sq (a p),mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm 2 D,pow_mul] at hH
    have h₂ := Nat.mul_le_mul_left (a (p-1)) hH
    have h₃ := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos (pow_pos (show 0 < p by omega) D) 2)
    omega
  constructor
  · intro q c hq hc
    have h₂ : c ≤ p-1 := hc.symm ▸ Nat.le_mul_of_pos_left c (show 0 < q by
      exact Nat.pos_of_mul_pos_right (by omega : 0 < q*c))
    have h₃ : c*(p+1) ≤ p^2 := by
      apply (Nat.mul_le_mul_right _ h₂).trans
      rw [Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
      omega
    exact (hl q c hq hc).resolve_left ((increasing.monotone h₃).trans h₁).not_gt
  · intro q c hq' hq hc
    have h₂ : c ≤ p := by have := Nat.mul_le_mul_right c hq'; omega
    have h₃ : c*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h₂
    exact (hu q c hq' hq hc).resolve_left ((increasing.monotone h₃).trans h₁).not_gt

theorem zero_polynomial (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c H R : ℕ, q^1601 ≤ p → p-1 = q*c →
      a (p^2) = a p * (a (p-1)*H+1) →
      R*(a (c*(p+1)) - a (c*p)) = a (p-1) →
      p^(2*D) < H := by
  filter_upwards [multiplier D,eventually_ge_atTop 3] with p hw hp q c H R hq hc ha hR
  by_contra! hh
  have hi := (hw H ha hh).1 q c hq hc
  have hy : 0 < a (p-1) := (Nat.zero_le _).trans_lt (increasing (by omega : 0 < p-1))
  have h₀ := Nat.pos_of_mul_pos_right (show 0 < R*(a (c*(p+1))-a (c*p)) by omega)
  have h₁ := Nat.le_mul_of_pos_left (a (c*(p+1))-a (c*p)) h₀
  have h₂ := increasing (show p-1 < p by omega)
  have h₃ := Nat.le_mul_of_pos_left (a p) (pow_pos (show 0 < p by omega) D)
  omega

end A211384Shift

#print axioms A211384Shift.multiplier
#print axioms A211384Shift.zero_polynomial
