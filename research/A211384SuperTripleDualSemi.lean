import A211384SuperTripleDualComparable

/-!
# Constraints on bounded quotient falls at semiprimes

The constant here can be any fixed bound for the small quotient.
No assumptions on any earlier counterexamples are needed.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {m n p q k D K C : ℕ}

theorem greedy_cap (hn : 3≤n) (hv : Q 2 n≤C) (hw : Q 2 n<Q 2 (n-1)) :
    a (2*n) ≤ C^2 * M n := by
  have hm : a n ≤ a (n-1)+M n := by
    have hr : a n = (a (n-1)/M n+1)*M n := recurrence n hn
    rw [add_mul,one_mul] at hr
    have := Nat.div_mul_le_self (a (n-1)) (M n)
    omega
  have hh := Nat.mul_le_mul_right (a (n-1)) (show Q 2 n+1 ≤ Q 2 (n-1) by omega)
  rw [add_mul,one_mul,mul_Q 2 (n-1)] at hh
  have hi := increasing (by omega : 2*(n-1)<2*n)
  have hu := Nat.mul_le_mul_left (Q 2 n) hm
  rw [mul_add,mul_Q 2 n] at hu
  have h₁ := Nat.mul_le_mul_right (M n) hv
  have h₂ : M n ∣ a n := by
    rw [show a n = (a (n-1)/M n+1)*M n from recurrence n hn]
    exact dvd_mul_left ..
  have h₃ : a n ≤ C*M n := by
    obtain ⟨j,hj⟩ := h₂
    have hj' : j≤C := by
      by_contra! hh'
      have := Nat.mul_le_mul_left (M n) (show C+1 ≤ j by omega)
      rw [mul_add,mul_one,mul_comm (M n) C] at this
      omega
    rw [hj,mul_comm]
    exact Nat.mul_le_mul_right _ hj'
  rw [←mul_Q,sq,mul_assoc]
  exact Nat.mul_le_mul hv h₃

theorem semi_lcm (hp : p.Prime) (hq : q.Prime) : M (p*q) ∣ (a p).lcm (a q) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  have hm₀ : m≠1 := by rintro rfl;omega
  obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hm₀
  have h : p*q=t*(d*u) := by rw [hm,hu];ring
  rcases ht.dvd_mul.mp (show t∣p*q from ⟨_,h⟩) with h₀|h₀
  · rw [(Nat.prime_dvd_prime_iff_eq ht hp).mp h₀] at h
    exact (term_dvd ⟨u,Nat.eq_of_mul_eq_mul_left hp.pos h⟩).trans (Nat.dvd_lcm_right ..)
  rw [(Nat.prime_dvd_prime_iff_eq ht hq).mp h₀,mul_comm p q] at h
  exact (term_dvd ⟨u,Nat.eq_of_mul_eq_mul_left hq.pos h⟩).trans (Nat.dvd_lcm_left ..)

theorem semi_cap (hp : p.Prime) (hq : q.Prime)
    (hv : Q 2 (p*q)≤C) (hw : Q 2 (p*q)<Q 2 (p*q-1)) :
    (a p).gcd (a q)*a (2*(p*q)) ≤ C^2*(a p*a q) ∧
    a (2*(p*q)) ≤ C^2*(a p*a q) := by
  have hn := Nat.mul_le_mul hp.two_le hq.two_le
  have h := (greedy_cap (by omega) hv hw).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.lcm_pos (apos hp.pos) (apos hq.pos))
      (semi_lcm hp hq)))
  have h₀ := Nat.mul_le_mul_left ((a p).gcd (a q)) h
  rw [mul_left_comm _ (C^2),Nat.gcd_mul_lcm] at h₀
  exact ⟨h₀,(Nat.le_mul_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (apos hp.pos))).trans h₀⟩

theorem narrow_fall (hD : 0<D) (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p.Prime → q.Prime → p≤q → q≤2*p →
      Q 2 (p*q)≤C → Q 2 (p*q)<Q 2 (p*q-1) → D*(q-p)<p := by
  filter_upwards [growth hD (C^2)] with p h q hp hq ho hu hv hw
  exact lt_of_not_ge fun h' => (h q ho h' hu hq).not_ge (semi_cap hp hq hv hw).2

theorem small_gcd (K C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p.Prime → q.Prime → p≤q → q≤K*p →
      Q 2 (p*q)≤C → Q 2 (p*q)<Q 2 (p*q-1) →
      (a p).gcd (a q) < C^2 ∧
      (a p).gcd (a q)*(a (7*p/6)*a (7*q/6)) < C^2*(a p*a q) := by
  filter_upwards [comparable K] with p h q hp hq ho hu hv hw
  have h₀ := Nat.gcd_pos_of_pos_left (a q) (apos hp.pos)
  have h₁ := (Nat.mul_lt_mul_of_pos_left (h q ho hu) h₀).trans_le (semi_cap hp hq hv hw).1
  have h₂ : a p*a q ≤ a (7*p/6)*a (7*q/6) :=
    Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega))
  exact ⟨Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h₂).trans_lt h₁),h₁⟩

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.narrow_fall
#print axioms SuperGrowth.Triple.Dual.small_gcd
