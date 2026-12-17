import A211384Reflect19Count

/-!
# A dichotomy at prime-power terms

For a tight unit step with a(n) a power of a prime and no earlier
counterexample, either n is an exact prime square, or n has at least
38 distinct prime divisors.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r E : ℕ}

theorem power_alternatives (h : Tight n) (he : ¬Earlier n)
    (hr : r.Prime) (hs : a n=r^E) :
    (∃ p, p.Prime ∧ n=p^2 ∧ a n=(a p)^2) ∨ 38 ≤ n.primeFactors.card := by
  by_cases hl : 3 ≤ n.primeFactorsList.length
  · exact .inr (power_count h he hl hr hs)
  left
  have hn := h.bad.1
  have hc := h.bad.2.1
  have hv := Nat.prod_primeFactorsList (show n≠0 by omega)
  cases hm : n.primeFactorsList with
  | nil =>
    rw [hm,List.prod_nil] at hv
    omega
  | cons p L =>
    have hp := Nat.prime_of_mem_primeFactorsList (show p∈n.primeFactorsList by simp [hm])
    cases L with
    | nil =>
      rw [hm,List.prod_cons,List.prod_nil,mul_one] at hv
      exact (hc (hv ▸ hp)).elim
    | cons q L =>
      have hq := Nat.prime_of_mem_primeFactorsList (show q∈n.primeFactorsList by simp [hm])
      rw [hm,List.length_cons,List.length_cons] at hl
      have hL : L=[] := List.length_eq_zero_iff.mp (by omega)
      rw [hm,hL,List.prod_cons,List.prod_cons,List.prod_nil,mul_one] at hv
      subst n
      have hp' := (h.prime hp (dvd_mul_right ..)).2.1
      have hq' := (h.prime hq (dvd_mul_left ..)).2.1
      rw [mul_comm] at hq'
      have hv' := (alignment hp.one_lt hp' hq.one_lt).2
      have hw' := (alignment hq.one_lt hq' hp.one_lt).2
      have : q=p := le_antisymm hw' hv'
      subst q
      exact ⟨p,hp,by rw [sq],by rw [sq,h.mul (dvd_refl _)]⟩

end A211384Reflect19
#print axioms A211384Reflect19.power_alternatives
