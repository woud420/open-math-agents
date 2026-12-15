import A211384EdgeHalf

/-!
# The half index and the preceding odd index cannot both be prime powers
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop A211384Prong
set_option maxHeartbeats 2000000

theorem power_ceiling {m r e : ℕ} (hm : 13≤ m) (hr : r.Prime) (he : m=r^(e+1))
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m)) :
    mult 2 m*M m ≤ a (m-1) := by
  have h₀ : 2<r := by
    have := (half_facts hm ha).1
    have h₁ : r∣m := by rw [he];exact dvd_pow_self _ (by omega)
    have := hr.two_le
    by_contra! h;rw [show r=2 by omega] at h₁;omega
  have h₁ : M m * carry 2 m∣a (2*r^e) := by
    have hd : M m∣a (2*r^e) := by
      apply Finset.lcm_dvd
      intro d hd
      obtain ⟨hd₀,hd₁⟩ := Nat.mem_properDivisors.mp hd
      rw [he] at hd₀ hd₁
      obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow hr).mp hd₀
      have h₂ : i≤e := by by_contra! hn;rw [show i=e+1 by omega] at h;omega
      exact term_dvd ((show d∣r^e by rw [h];exact pow_dvd_pow _ h₂).trans (dvd_mul_left ..))
    obtain ⟨t,ht⟩ := hd
    rw [ht]
    apply Nat.mul_dvd_mul_left
    apply (scaled_dvd (by decide : 0<2)).mpr
    intro d hd
    obtain ⟨hd₀,hd₁⟩ := Nat.mem_properDivisors.mp hd
    rw [he] at hd₀ hd₁
    obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow hr).mp hd₀
    have h₂ : i≤e := by by_contra! hn;rw [show i=e+1 by omega] at h;omega
    rw [←ht,h]
    exact term_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h₂))
  have h₂ : 2*r^e≤ m-1 := by
    rw [he,pow_succ']
    exact Nat.le_sub_one_of_lt (Nat.mul_lt_mul_of_pos_right h₀ (pow_pos hr.pos _))
  apply le_trans _ (increasing.monotone h₂)
  apply Nat.le_of_dvd (pos _ (Nat.mul_pos (by decide) (pow_pos hr.pos _)))
  rw [mul_comm]
  exact (Nat.mul_dvd_mul_left _ (odd_step (by omega) hM)).trans h₁

theorem odd_ceiling {m r e : ℕ} (hm : 14≤ m) (hr : r.Prime) (he : 2*m-1=r^(e+1))
    (ha : a (2*m)=2*a (2*m-1)+1) :
    2*M (2*m-1)<a m := by
  have h₀ : 5≤r := by
    have h₁ : r∣2*m-1 := by rw [he];exact dvd_pow_self _ (by omega)
    have := hr.two_le
    by_contra! h
    interval_cases r
    · omega
    · have h₂ : 3≤e+1 := by
        by_contra! h₃
        have h₄ : e≤1 := by omega
        interval_cases e <;> norm_num at he <;> omega
      exact (half_facts (by omega) ha).2.2.2.2 27 (by rw [he];exact pow_dvd_pow 3 h₂)
        (by decide +kernel)
    · exact (by decide : ¬Nat.Prime 4) hr
  have h₁ : 2*r^e< m := by
    rw [pow_succ'] at he
    have := Nat.mul_le_mul_right (r^e) h₀
    omega
  have h₂ := power_modulus hr e
  rw [he]
  exact ((Nat.mul_le_mul_left 2 h₂).trans (double_le (pow_pos hr.pos _))).trans_lt
    (increasing h₁)

theorem power_pair {m p q i j : ℕ} (hm : 14≤ m) (hp : p.Prime) (hq : q.Prime)
    (hm' : m=p^i) (ht : 2*m-1=q^j)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m)) : False := by
  cases i with
  | zero => simp at hm';omega
  | succ i =>
    cases j with
    | zero => simp at ht;omega
    | succ j =>
      have h₀ := power_ceiling (by omega) hp hm' ha hM
      have h₁ := odd_ceiling hm hq ht ha
      rcases half_margin (by omega) ha with h|h <;> omega

#print axioms power_pair
end A211384Edge
