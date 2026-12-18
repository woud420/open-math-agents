import A211384SuperTripleOffsetDivisors

/-!
# Bounding every row at an arbitrary decrease of a quotient
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open PairWindow
theorem scale_cap (hn : 3≤n) (ht : 2≤t) (hw : Q t n<Q t (n-1)) :
    a (2*n) ≤ Q t n^2 * M n := by
  have hm : a n ≤ a (n-1)+M n := by
    have hr : a n = (a (n-1)/M n+1)*M n := recurrence n hn
    rw [add_mul,one_mul] at hr
    have := Nat.div_mul_le_self (a (n-1)) (M n)
    omega
  have h₁ := Nat.mul_le_mul_right (a (n-1)) (show Q t n+1 ≤ Q t (n-1) by omega)
  rw [add_mul,one_mul,mul_Q t (n-1)] at h₁
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (show n-1<n by omega)
    (by omega : 0<t))
  have h₃ := Nat.mul_le_mul_left (Q t n) hm
  rw [mul_add,mul_Q t n] at h₃
  have h₄ : M n ∣ a n := by
    rw [show a n = (a (n-1)/M n+1)*M n from recurrence n hn]
    exact dvd_mul_left ..
  have h₅ : a n ≤ Q t n*M n := by
    obtain ⟨j,hj⟩ := h₄
    have hj' : j≤Q t n := by
      by_contra! hh'
      have := Nat.mul_le_mul_left (M n) (show Q t n+1 ≤ j by omega)
      rw [mul_add,mul_one,mul_comm (M n) (Q t n)] at this
      omega
    rw [hj,mul_comm]
    exact Nat.mul_le_mul_right _ hj'
  apply (increasing.monotone (Nat.mul_le_mul_right n ht)).trans
  rw [←mul_Q,sq,mul_assoc]
  exact Nat.mul_le_mul_left _ h₅

theorem arbitrary_drop (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) →
      ∀ p : ℕ, 2≤p → p∣n → p^k*a p<(Q t n^2*row n p)^2 := by
  filter_upwards [over_all k,eventually_ge_atTop 3] with n h hn t ht hw p hp hd
  have ha : row n p*a (n/p)=M n := Nat.div_mul_cancel
    (Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hp⟩))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (n/p)^2)
  rw [←mul_pow,mul_assoc (Q t n^2),ha,mul_assoc,mul_comm (a p)]
  exact (h p hp hd).trans_le (Nat.pow_le_pow_left (scale_cap hn ht hw) _)

theorem uniform_drop (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
      ∀ p : ℕ, 2≤p → p∣n → p^k*a p<row n p^2 := by
  filter_upwards [arbitrary_drop (4*C+k)] with n h t ht hw hv p hp hd
  have h₀ : Q t n≤p^C := hv.trans ((Nat.lt_two_pow_self (n:=C)).le.trans
    (Nat.pow_le_pow_left hp _))
  have h₁ := (h t ht hw p hp hd).trans_le
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₀ _)) _)
  rw [pow_add,mul_assoc,mul_pow,←pow_mul,←pow_mul,show C*(2*2)=4*C by omega] at h₁
  exact Nat.lt_of_mul_lt_mul_left h₁

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.scale_cap
#print axioms SuperGrowth.Triple.Offset.arbitrary_drop
#print axioms SuperGrowth.Triple.Offset.uniform_drop
