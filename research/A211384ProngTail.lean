import A211384ProngQuotient

/-!
# The last change of a doubling quotient

Fix an endpoint e with v=a(2e)/a(e).  If an earlier quotient differs,
either the doubled span is wider than a(e) or the final change is a
drop.  A drop at i forces the rounding multiplier a(i)/M(i) to be at
most v.  Moreover if 3 does not divide v then the tail starting at i
contains no prime.  At prime-square unit steps the condition 3∤v holds
whenever the scale H is not 2 modulo 3.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem change {b e v : ℕ} (hb : 3≤b) (hbe : b≤e)
    (he : mult 2 e=v) (hu : mult 2 b≠v) :
    a (2*b)+a e<a (2*e) ∨
    ∃ n, b<n ∧ n≤e ∧ v<mult 2 (n-1) ∧
      a (n-1)+2≤v*(a n-a (n-1)) ∧
      a (n-1)+2≤v*M n ∧ a n≤v*M n ∧
      (∀ t, n≤t → t≤e → mult 2 t=v) := by
  classical
  have hs : ∃ n, b≤n ∧ ∀ t, n≤t → t≤e → mult 2 t=v :=
    ⟨e,hbe,fun t ht ht' => by rw [show t=e by omega];exact he⟩
  let n := Nat.find hs
  obtain ⟨h₀,h₁⟩ := Nat.find_spec hs
  change b≤n at h₀
  change ∀ t, n≤t → t≤e → mult 2 t=v at h₁
  have h₂ : n≤e := Nat.find_min' hs
    ⟨hbe,fun t ht ht' => by rw [show t=e by omega];exact he⟩
  have h₃ : b<n := by
    by_contra! hh
    exact hu (h₁ b hh hbe)
  have h₄ : mult 2 (n-1)≠v := by
    intro hh
    have h : n≤n-1 := by
      apply Nat.find_min' hs
      refine ⟨by omega,fun t ht ht' => ?_⟩
      by_cases h : t=n-1
      · rw [h];exact hh
      exact h₁ t (by omega) ht'
    omega
  have h₅ : mult 2 n=v := h₁ n le_rfl h₂
  rcases lt_or_gt_of_ne h₄ with h|h
  · left
    have h₆ := increasing.monotone (Nat.mul_le_mul_left 2 (show b≤n-1 by omega))
    have h₇ := increasing (show n-1<e by omega)
    have h₈ := Nat.mul_le_mul_right (a e) (show mult 2 (n-1)+1≤v by omega)
    have h₉ := Nat.mul_lt_mul_of_pos_left h₇
      (show 0<mult 2 (n-1) from lt_of_lt_of_le (by decide) (mult_lower (by omega) 2))
    rw [add_mul,one_mul] at h₈
    rw [mult_eq 2 (n-1)] at h₆
    rw [mult_eq 2 e,he]
    omega
  have h₆ := increasing.add_le_nat 2 (2*(n-1))
  rw [show 2+2*(n-1)=2*n by omega,mult_eq 2 (n-1),mult_eq 2 n,h₅] at h₆
  have h₇ := Nat.mul_le_mul_right (a (n-1)) (show v+1≤mult 2 (n-1) by omega)
  rw [add_mul,one_mul] at h₇
  have h₈ : a (n-1)+2≤v*(a n-a (n-1)) := by rw [Nat.mul_sub];omega
  have h₉ := greedy n (by omega)
  have h₁₀ := h₈.trans (Nat.mul_le_mul_left v h₉)
  refine .inr ⟨n,h₃,h₂,h,h₈,h₁₀,?_,h₁⟩
  have h₁₁ : M n∣a n := by
    unfold M
    apply Finset.lcm_dvd
    exact fun _ hi => term_dvd (Nat.mem_properDivisors.mp hi).1
  by_contra! hn
  have h₁₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hn)
    (Nat.dvd_sub h₁₁ (dvd_mul_left (M n) v))
  omega

theorem tail {b e v : ℕ} (hb : 3≤b) (hbe : b≤e)
    (he : mult 2 e=v) (hv : ¬3∣v) (hu : mult 2 b≠v) :
    a (2*b)+a e<a (2*e) ∨
    ∃ n, b<n ∧ n≤e ∧ v<mult 2 (n-1) ∧
      a (n-1)+2≤v*(a n-a (n-1)) ∧
      a (n-1)+2≤v*M n ∧ a n≤v*M n ∧
      (∀ t, n≤t → t≤e → mult 2 t=v ∧ 3∣a t ∧ ¬t.Prime) := by
  rcases change hb hbe he hu with h|⟨n,hn,hn',h₁,h₂,h₃,h₄,h₅⟩
  · exact .inl h
  refine .inr ⟨n,hn,hn',h₁,h₂,h₃,h₄,fun t ht ht' => ?_⟩
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 t))
  rw [mult_eq,h₅ t ht ht'] at h₆
  have h₇ := (Nat.prime_three.dvd_mul.mp h₆).resolve_left hv
  exact ⟨h₅ t ht ht',h₇,fun hp => three_not_prime_term hp (by omega) h₇⟩

#print axioms change
#print axioms tail
end A211384Prong
