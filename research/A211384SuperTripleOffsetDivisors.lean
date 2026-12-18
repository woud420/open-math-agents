import A211384SuperTripleOffsetThreshold
import A211384SuperTriplePairRows

/-!
# Uniform growth at every divisor, including a composite or the full index
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open PairWindow
theorem over_all (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 2≤p → p∣n →
      p^k*(a (n/p)^2*a p)<a (2*n)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (full_product (by decide : (0:ℕ)<1) k)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3,
    superpolynomial k] with n hn hn' h p hp hd
  have he := Nat.mul_div_cancel' hd
  have hy := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hd) (by omega)
  rcases eq_or_ne (n/p) 1 with h₀|h₀
  · rw [h₀,mul_one] at he
    rw [h₀,he,show a 1=1 by decide,one_pow,one_mul,sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (h.trans (increasing (by omega : n<2*n)))
      (increasing (by omega))
  exact hN (2*n) (by omega) (n/p) p (by omega) hp (by rw [mul_comm (n/p),he];omega)

theorem modulus_growth (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) →
      ∀ p : ℕ, 2≤p → p∣n → p^k*(a (n/p)^2*a p)<M n^2 := by
  filter_upwards [over_all (k+4),eventually_ge_atTop 3] with n h hn hv hw p hp hd
  have h₁ := (h p hp hd).trans_le (Nat.pow_le_pow_left (two_m hn hv hw) _)
  have h₂ := Nat.pow_le_pow_left hp 4
  rw [pow_add,mul_comm (p^k),mul_assoc,mul_pow] at h₁
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _ h₂).trans_lt h₁)

theorem row_growth (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) →
      ∀ p : ℕ, 2≤p → p∣n → p^k*a p<row n p^2 := by
  filter_upwards [modulus_growth k,eventually_ge_atTop 3] with n h hn hv hw p hp hd
  have ha : row n p*a (n/p)=M n := Nat.div_mul_cancel
    (Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hp⟩))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (n/p)^2)
  rw [←mul_pow,ha,mul_assoc,mul_comm (a p)]
  exact h hv hw p hp hd

theorem divisor_growth (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n≤C → ∀ p : ℕ, 2≤p → p∣n → p^k*a p<Q p (n/p)^2 := by
  filter_upwards [over_all (k+2*C)] with n h hv p hp hd
  have h₁ := h p hp hd
  have h₂ : Q 2 n≤p^C := hv.trans (Nat.lt_two_pow_self (n:=C) |>.le.trans
    (Nat.pow_le_pow_left hp _))
  have h₃ : a (2*n)≤p^C*(Q p (n/p)*a (n/p)) := by
    rw [mul_Q,Nat.mul_div_cancel' hd,←mul_Q]
    exact Nat.mul_le_mul_right _ h₂
  have h₄ := h₁.trans_le (Nat.pow_le_pow_left h₃ _)
  rw [pow_add,mul_comm 2 C,pow_mul,mul_pow,mul_pow] at h₄
  apply Nat.lt_of_mul_lt_mul_right (a:= (p^C)^2*a (n/p)^2)
  convert h₄ using 1 <;> ring

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.over_all
#print axioms SuperGrowth.Triple.Offset.modulus_growth
#print axioms SuperGrowth.Triple.Offset.row_growth
#print axioms SuperGrowth.Triple.Offset.divisor_growth
