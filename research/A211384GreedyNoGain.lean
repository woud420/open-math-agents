import A211384GreedyPowerPair

/-!
# Recovering the factor of three from a prime-power term at the upper half-index
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem factor_two {E X r k : ℕ} (hr : r.Prime) (hk : E=r^k)
    (he : E%2=1) (hx : 1≤X) (hd : E∣X^2-1) :
    E∣X+1 ∨ E∣X-1 := by
  by_cases h : k=0
  · left;rw [hk,h,pow_zero];simp
  have h₀ : r∣E := hk.symm ▸ dvd_pow_self _ h
  have h₁ : ¬r∣2 := fun h' => ((Nat.dvd_prime Nat.prime_two).mp h').elim hr.ne_one
    (by intro heq;subst r;omega)
  rw [show X^2-1=(X+1)*(X-1) by simpa using Nat.pow_two_sub_pow_two X 1,hk] at hd
  rw [hk]
  by_cases h₂ : r∣X-1
  · have h₃ : ¬r∣X+1 := by
      intro h'
      exact h₁ (by simpa only [show X+1-(X-1)=2 by omega] using Nat.dvd_sub h' h₂)
    exact .inr (hr.prime.pow_dvd_of_dvd_mul_left k h₃ hd)
  exact .inl (hr.prime.pow_dvd_of_dvd_mul_right k h₂ hd)

theorem quotient_classes {K E X : ℕ} (h₀ : 2≤K) (he : 1<E)
    (hX : X+K=K*E+1) (h : E∣X+1 ∨ E∣X-1) :
    E∣K-2 ∨ E∣K := by
  have h₁ := Nat.mul_le_mul_left K (show 1≤E by omega)
  rw [mul_one] at h₁
  rcases h with h|h
  · have h₂ := Nat.dvd_sub (dvd_mul_left E K) h
    exact .inl (by rwa [show K*E-(X+1)=K-2 by omega] at h₂)
  have h₂ := Nat.dvd_sub (dvd_mul_left E K) h
  exact .inr (by rwa [show K*E-(X-1)=K by omega] at h₂)

#print axioms factor_two
#print axioms quotient_classes
end A211384Greedy
