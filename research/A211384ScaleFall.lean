import A211384Super

/-!
# Excluding a last drop at a prime times a bounded prime power

A drop in the doubling quotient to two forces a(2n) ≤ 4M(n).
For n = q^(k+1) r with q,r prime, every proper divisor divides q^(k+1)
or q^k r. This puts a(2n) and a(q^k r) within a bounded factor
for bounded q^(k+1), contradicting growth on a scale of at least four.
-/

namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def Fall (n : ℕ) : Prop :=
  a (2*n)=2*a n ∧ 3*a (n-1)≤a (2*(n-1))

theorem low {n : ℕ} (hn : 3≤n) (hf : Fall n) :
    a (2*n)≤4*(n.properDivisors.lcm a) := by
  obtain ⟨h₀,h₁⟩ := hf
  have h₂ := increasing (show 2*(n-1)<2*n by omega)
  let M := n.properDivisors.lcm a
  have h₃ := recurrence n hn
  change a n=(a (n-1)/M+1)*M at h₃
  have h₄ := Nat.div_mul_le_self (a (n-1)) M
  rw [add_mul,one_mul] at h₃
  have h₅ : a (n-1)/M < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right M h
    omega
  change a (2*n)≤4*M
  have := Nat.mul_le_mul_right M (show a (n-1)/M≤1 by omega)
  omega

theorem modulus_bound {q r k : ℕ} (hq : q.Prime) (hr : r.Prime) :
    (q^(k+1)*r).properDivisors.lcm a ≤ a (q^(k+1))*a (q^k*r) := by
  have h₀ := hq.pos
  have h₁ := hr.pos
  apply Nat.le_of_dvd (Nat.mul_pos (pos _ (by positivity)) (pos _ (by positivity)))
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have h₂ : r∣d*m := by rw [←hm];exact dvd_mul_left ..
  rcases hr.dvd_mul.mp h₂ with h|h
  · obtain ⟨b,rfl⟩ := h
    have h₃ : q^(k+1)=b*m := by
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [←mul_assoc,←hm,mul_comm]
    obtain ⟨e,he,hb⟩ := (Nat.dvd_prime_pow hq).mp (show b∣q^(k+1) from ⟨m,h₃⟩)
    have h₄ : e≤k := by
      by_contra! hh
      rw [hb,show e=k+1 by omega,mul_comm r] at hlt
      omega
    have h₅ : r*b∣q^k*r := by
      rw [mul_comm r,hb]
      exact mul_dvd_mul (pow_dvd_pow q h₄) dvd_rfl
    exact dvd_mul_of_dvd_right (term_dvd h₅) _
  obtain ⟨b,rfl⟩ := h
  have h₃ : q^(k+1)=d*b := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [mul_left_comm,←hm,mul_comm]
  exact dvd_mul_of_dvd_left (term_dvd (show d∣q^(k+1) from ⟨b,h₃⟩)) _

theorem large_factor (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fall n → ∀ q r k : ℕ, q.Prime → r.Prime →
      n=q^(k+1)*r → B<q^(k+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (SuperGrowth.above_two (4*a B) 4 1 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop 3,eventually_gt_atTop (B*N)]
    with n hn hn' hf q r k hq hr he
  by_contra! h
  have h₀ := low hn hf
  rw [he] at h₀
  have h₁ : N ≤ q^k*r := by
    have h₂ : N≤r := by
      by_contra! hh
      exact hn'.not_ge (he.trans_le (Nat.mul_le_mul h hh.le))
    exact h₂.trans (Nat.le_mul_of_pos_left _ (by have := hq.pos;positivity))
  have h₃ := hN _ h₁ (2*(q^(k+1)*r)) (by
    rw [one_mul,pow_succ',mul_assoc,←mul_assoc 2]
    exact Nat.mul_le_mul_right _ (by have := hq.two_le;omega))
  apply h₃.not_ge
  apply h₀.trans
  rw [mul_assoc 4]
  exact Nat.mul_le_mul_left _ ((modulus_bound hq hr).trans
    (Nat.mul_le_mul_right _ (increasing.monotone h)))

#print axioms low
#print axioms modulus_bound
#print axioms large_factor
end A211384Scale
