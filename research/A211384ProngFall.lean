import A211384ProngEntry

/-!
# The start of an interval with doubling quotient two
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem odd_semiprime {n : ℕ} (hn : 8≤n) (hg : 3*a (n-1)<2*a n)
    (hv : mult 2 n=2) (ho : ¬2∣n) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    n≠p*q := by
  obtain ⟨d,⟨m,hm⟩,hd,hlt,hc,_⟩ := odd_source hn hg hv ho
  intro h
  have h₀ : p∣d*m := by rw [←hm,h];exact dvd_mul_right ..
  rcases hp.dvd_mul.mp h₀ with h₁|h₁
  · obtain ⟨r,rfl⟩ := h₁
    have h₂ : q=r*m := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [←mul_assoc,←hm,h])
    rcases (Nat.dvd_prime hq).mp (show r∣q from ⟨m,h₂⟩) with h₃|h₃
    · rw [h₃,mul_one] at hc
      exact hc hp
    rw [h₃] at hlt
    omega
  obtain ⟨r,rfl⟩ := h₁
  have h₂ : q=d*r := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_left_comm,←hm,h])
  exact hc (((Nat.dvd_prime hq).mp (show d∣q from ⟨r,h₂⟩)).resolve_left (by omega) ▸ hq)

theorem drop_two {n : ℕ} (hn : 8≤n) (hv : mult 2 n=2)
    (hw : 2<mult 2 (n-1)) :
    3*a (n-1)<2*a n ∧ (a n=M n ∨ a n=2*M n) ∧
    (∀ p k, Nat.Prime p → n≠p^k) ∧
    (∀ p q, Nat.Prime p → Nat.Prime q → n=p*q → 2∣n) := by
  have h₀ := increasing (show 2*(n-1)<2*n by omega)
  rw [mult_eq 2 (n-1),mult_eq 2 n,hv] at h₀
  have h₁ := (Nat.mul_le_mul_right (a (n-1)) (show 3≤mult 2 (n-1) by omega)).trans_lt h₀
  refine ⟨h₁,low_multiplier (by omega) h₁,no_power hn h₁,?_⟩
  intro p q hp hq he
  by_contra ho
  exact odd_semiprime hn h₁ hv ho hp hq he

theorem entry {e : ℕ} (he : 8≤e) (hv : mult 2 e=2) :
    ∃ n, 8≤n ∧ n≤e ∧ 2<mult 2 (n-1) ∧
      (∀ t, n≤t → t≤e → mult 2 t=2 ∧ 3∣a t ∧ ¬t.Prime) := by
  classical
  have hs : ∃ n, 7≤n ∧ ∀ t, n≤t → t≤e → mult 2 t=2 :=
    ⟨e,by omega,fun t ht ht' => by rw [show t=e by omega];exact hv⟩
  let n := Nat.find hs
  obtain ⟨h₀,h₁⟩ := Nat.find_spec hs
  change 7≤n at h₀
  change ∀ t, n≤t → t≤e → mult 2 t=2 at h₁
  have h₂ : n≤e := Nat.find_min' hs
    ⟨by omega,fun t ht ht' => by rw [show t=e by omega];exact hv⟩
  have h₃ : 8≤n := by
    by_contra! h
    exact (by decide +kernel : mult 2 7≠2) (h₁ 7 (by omega) (by omega))
  have h₄ : 2<mult 2 (n-1) := by
    by_contra! h
    have h₅ : n≤n-1 := by
      apply Nat.find_min' hs
      refine ⟨by omega,fun t ht ht' => ?_⟩
      by_cases h' : t=n-1
      · rw [h'];exact Nat.le_antisymm h (mult_lower (by omega) 2)
      exact h₁ t (by omega) ht'
    omega
  refine ⟨n,h₃,h₂,h₄,fun t ht ht' => ?_⟩
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 t))
  rw [mult_eq 2 t,h₁ t ht ht'] at h₆
  have h₇ := (Nat.prime_three.dvd_mul.mp h₆).resolve_left (by decide)
  exact ⟨h₁ t ht ht',h₇,fun h => three_not_prime_term h (by omega) h₇⟩

#print axioms odd_semiprime
#print axioms drop_two
#print axioms entry
end A211384Prong
