import A211384ProngConstant

/-!
# A large relative rise at a power of two propagates to the preceding power
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem power_modulus {r : ℕ} (hr : r.Prime) (k : ℕ) :
    M (r^(k+1)) ≤ a (r^k) := by
  apply Nat.le_of_dvd (pos _ (by have := hr.pos;positivity))
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₀,h₁⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨e,he,h⟩ := (Nat.dvd_prime_pow hr).mp h₀
  have h₂ : e≤k := by
    by_contra! hn
    rw [show e=k+1 by omega] at h
    omega
  exact term_dvd (by rw [h];exact pow_dvd_pow r h₂)

theorem double_le {i : ℕ} (hi : 0 < i) : 2*a i≤a (2*i) := by
  rw [mult_eq 2 i]
  exact Nat.mul_le_mul_right _ (mult_lower hi 2)

theorem low_multiplier {n : ℕ} (hn : 3≤n)
    (hg : 3*a (n-1)<2*a n) :
    a n=M n ∨ a n=2*M n := by
  have h₀ := greedy n hn
  have h₁ := modulus_dvd hn
  have h₂ : 0<a n := pos _ (by omega)
  have h₃ : a n<3*M n := by omega
  obtain ⟨r,hr⟩ := h₁
  have h₄ := Nat.lt_of_mul_lt_mul_left (show M n*r < M n*3 by
    rw [←hr,mul_comm];exact h₃)
  have h₅ := Nat.pos_of_mul_pos_left (hr ▸ h₂)
  interval_cases r <;> omega

theorem two_power (k : ℕ) (hl : 3≤k) :
    2*a (2^k) ≤ 3*a (2^k-1) := by
  induction k, hl using Nat.le_induction with
  | base => decide +kernel
  | succ k hl ih =>
    by_contra! h
    have hd : 8≤2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have he : 2^(k+1)=2*2^k := by rw [pow_succ,mul_comm]
    have h₀ := power_modulus Nat.prime_two k
    have h₁ := low_multiplier (show 3≤2^(k+1) by omega) h
    have h₂ := double_le (show 0<2^k-1 by omega)
    have h₃ := increasing (show 2*(2^k-1)<2^(k+1)-1 by omega)
    omega

theorem no_power {n : ℕ} (hn : 8≤n) (hg : 3*a (n-1)<2*a n)
    (r k : ℕ) (hr : r.Prime) : n≠r^k := by
  intro h
  subst n
  by_cases h : r=2
  · subst r
    have hl : 3≤k := by
      by_contra! hv
      interval_cases k <;> norm_num at hn
    exact (two_power k hl).not_gt hg
  cases k with
  | zero => simp at hn
  | succ k =>
    have h₀ := power_modulus hr k
    have h₁ := low_multiplier (by omega) hg
    have h₂ := hr.two_le
    have h₃ := pos _ (show 0<r^k by positivity)
    have h₄ := Nat.mul_le_mul_right (a (r^k))
      (show 3≤mult r (r^k) from le_trans (by omega) (mult_lower (by positivity) _))
    rw [←mult_eq,←pow_succ'] at h₄
    omega

#print axioms two_power
#print axioms no_power
end A211384Prong
