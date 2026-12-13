import A211384WideGridSquare
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev

/-!
# Many large prime index divisors in the last p positions

For p≥2, each prime q dividing C(p²−1,p) contributes a power less
than p². The binomial coefficient is at least (p−1)^p. Thus there
are asymptotically at least (1/2−o(1))p different prime factors.
Discarding primes through p does not change that lower proportion.
Each surviving q has exactly one multiple in [p²−p,p²).
-/

namespace A211384Wide
open Finset Filter
set_option maxHeartbeats 2000000

def bigPrimes (p : ℕ) := ((p^2-1).choose p).primeFactors \ p.primesLE

theorem big_prime_count {p : ℕ} (hp : 2≤p) :
    (p-1)^p ≤ (p^2)^(#(bigPrimes p)+p.primeCounting) := by
  let N := p^2-1
  have hp₀ : 0<p := by omega
  have hN : p≤N := by
    unfold N
    have : p+1≤p^2 := by nlinarith
    omega
  have hc := Nat.choose_pos hN
  have h₀ : p*(p-1)=N+1-p := by
    unfold N
    rw [Nat.mul_sub,mul_one,sq,Nat.sub_add_cancel (by nlinarith)]
  have h₁ : (p-1)^p≤N.choose p := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp₀ p)
    rw [←mul_pow,h₀]
    have h₂ := Nat.pow_sub_le_descFactorial N p
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h₂
    exact h₂.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow p))
  let S := (N.choose p).primeFactors
  have h₂ : N.choose p = ∏ q∈S,q^((N.choose p).factorization q) :=
    (Nat.prod_factorization_pow_eq_self hc.ne').symm
  have h₃ : #S≤#(bigPrimes p)+p.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    refine (card_le_card (show S⊆bigPrimes p∪p.primesLE from ?_)).trans
      (card_union_le ..)
    intro q hq
    by_cases h : q∈p.primesLE
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
  refine h₁.trans (h₂.le.trans (le_trans (b:=(p^2)^#S) ?_
    (Nat.pow_le_pow_right (by positivity) h₃)))
  rw [←prod_const]
  apply Finset.prod_le_prod
  intro q hq
  have hq₀ := Nat.prime_of_mem_primeFactors hq
  have hn : N≠0 := by omega
  exact (Nat.pow_le_pow_right hq₀.pos Nat.factorization_choose_le_log).trans
    ((Nat.pow_log_le_self q hn).trans (Nat.sub_le _ _))

theorem big_prime_many (ε : ℝ) (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop, (1/2-ε)*(p:ℝ) ≤ #(bigPrimes p) := by
  have h₀ := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have h₁ := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 3,h₀,h₁.eventually (eventually_ge_atTop
    ((Real.log 2 + 2*(Real.log 4+1))/(2*ε)))] with p hp hc hl
  rw [Nat.floor_natCast] at hc
  change (Real.log 2 + 2*(Real.log 4+1))/(2*ε)≤Real.log p at hl
  rw [div_le_iff₀ (by positivity)] at hl
  have hp₀ : 0<(p:ℝ) := by positivity
  have hp₁ : 0<Real.log p := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  rw [le_div_iff₀ hp₁] at hc
  have h₂' : 0<((p-1:ℕ):ℝ) := by exact_mod_cast (show 0<p-1 by omega)
  have h₂ := Real.log_le_log
    (by positivity : 0<((p-1:ℕ):ℝ)^p)
    (show ((p-1:ℕ):ℝ)^p≤((p:ℝ)^2)^(#(bigPrimes p)+p.primeCounting)
      by exact_mod_cast big_prime_count (show 2≤p by omega))
  rw [Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_add] at h₂
  norm_num at h₂
  have h₃ := Real.log_le_log hp₀ (by exact_mod_cast
    (show p≤2*(p-1) by omega) : (p:ℝ)≤2*((p-1:ℕ):ℝ))
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  apply le_of_mul_le_mul_right _ hp₁
  linarith only [h₂,hc,mul_le_mul_of_nonneg_left hl hp₀.le,
    mul_le_mul_of_nonneg_left h₃ hp₀.le]

theorem big_prime_witness {p q : ℕ} (hp : 2≤p) (hq : q∈bigPrimes p) :
    p<q ∧ q.Prime ∧ ∃ t : ℕ, 0<t ∧ t<p ∧ p*(p-1)≤q*t ∧ q*t<p^2 := by
  obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hq
  have hq₀ := Nat.prime_of_mem_primeFactors h₀
  have hq₁ : p<q := lt_of_not_ge fun h => h₁ (Nat.mem_primesLE.mpr ⟨h,hq₀⟩)
  have h₂ := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h₀) p.factorial
  rw [←Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range] at h₂
  obtain ⟨i,hi,hi'⟩ := ((Nat.prime_iff.mp hq₀).dvd_finsetProd_iff _).mp h₂
  obtain ⟨t,ht⟩ := hi'
  have hi₀ := mem_range.mp hi
  have hp₀ : p≤p*p := Nat.le_mul_of_pos_right p (by omega)
  have h₃ : p*(p-1)≤q*t := by rw [Nat.mul_sub,mul_one];rw [sq] at ht;omega
  have h₄ : q*t<p^2 := by rw [sq] at ht ⊢;omega
  have h₅ : 0<t := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (Nat.mul_pos (by omega) (by omega)) h₃)
  have h₆ : t<p := Nat.lt_of_mul_lt_mul_left
    (show p*t<p*p by rw [←sq];exact (Nat.mul_lt_mul_of_pos_right hq₁ h₅).trans h₄)
  exact ⟨hq₁,hq₀,t,h₅,h₆,h₃,h₄⟩

#print axioms big_prime_count
#print axioms big_prime_many
#print axioms big_prime_witness
end A211384Wide
