import A211384AdjacentAny

/-!
# Consecutive quotients when the larger index divides the upper term
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

/-- Inside [p,q] the two multipliers of a common multiple below n−1
must be consecutive. The increase from p to q can then only be one. -/
theorem reverse_interval {p q n U x y b : ℕ} (_hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a q*U) (hb : a (n-1)=a p*(U+1))
    (hx : p≤x) (hy : x<y) (hy' : y≤q)
    (hb₀ : 0<b) (hl : b<n-1) (hd : x∣b) (he : y∣b) :
    a q=a p+1 := by
  have h₀ := hu.2.2.2.2
  have h₁ := increasing hpq
  have h₂ := increasing hy
  have h₃ := increasing.monotone hx
  have h₄ := increasing.monotone hy'
  obtain ⟨i,hi⟩ := term_dvd hd
  obtain ⟨j,hj⟩ := term_dvd he
  have hj₀ : 0<j := Nat.pos_of_mul_pos_left (by rw [←hj];exact pos _ hb₀)
  have h₅ : j< i := Nat.lt_of_mul_lt_mul_left (show a x*j<a x*i by
    rw [←hi,hj];exact Nat.mul_lt_mul_of_pos_right h₂ hj₀)
  have h₇ : i<U+1 := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right i h₃).trans_lt (by rw [←hi,←hb];exact increasing hl))
  have h₈ := Nat.mul_le_mul_left (a x) h₅
  rw [Nat.mul_succ,←hi] at h₈
  have h₉ := Nat.mul_le_mul_right j h₃
  have h₁₀ := Nat.mul_le_mul_right j h₄
  have h₁₁ := Nat.mul_le_mul_right (a q-a p) (show j+1≤U by omega)
  rw [add_mul,one_mul,mul_comm j,mul_comm U,Nat.sub_mul,Nat.sub_mul] at h₁₁
  rw [mul_add,mul_one] at hb
  have := Nat.mul_le_mul_right U h₁.le
  omega

#print axioms reverse_interval
end A211384Adjacent
