import A211384EdgeFourth
import A211384ScalePowerFloor

/-!
# Obstructions to exact lcms at products of two primes
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Drop A211384Global

variable {p q d : ℕ}

theorem semi_upper (hp : p.Prime) (hq : q.Prime) :
    M (p*q) ∣ (a p).lcm (a q) := by
  apply from_cofactors (Nat.mul_pos hp.pos hq.pos)
  intro r hr
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  rcases hr.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h,Nat.mul_div_cancel_left _ hp.pos]
    exact Nat.dvd_lcm_right ..
  rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h,Nat.mul_div_cancel _ hq.pos]
  exact Nat.dvd_lcm_left ..

theorem semi_exact (hp : p.Prime) (hq : q.Prime) (ha : a (p*q)=M (p*q)) :
    a (p*q)=(a p).lcm (a q) ∧ mult p q*(a p).gcd (a q)=a p := by
  have h : a (p*q)=(a p).lcm (a q) := Nat.dvd_antisymm
    (ha ▸ semi_upper hp hq) (Nat.lcm_dvd (term_dvd (dvd_mul_right ..))
      (term_dvd (dvd_mul_left ..)))
  refine ⟨h,Nat.eq_of_mul_eq_mul_right (pos q hq.pos) ?_⟩
  rw [mul_comm (mult p q),mul_assoc,←mult_eq,h,Nat.gcd_mul_lcm]

theorem semi_large (hp : p.Prime) (hq : q.Prime) (ha : a (p*q)=M (p*q))
    (hl : 5000000 < p*q) (hu : p*q ≤ 2^128) (h₀ : 4 ≤ p) :
    120 ≤ p := by
  by_contra! h
  have h₁ : 200 ≤ q := by
    by_contra! hq'
    have := Nat.mul_le_mul (show p ≤ 119 by omega) (show q ≤ 199 by omega)
    omega
  have h₂ := small_coeff ⟨p,h⟩ h₀
  change a p < coeff p at h₂
  have h₃ := coeff_bound h₁ hu
  rw [mult_eq p q] at h₃
  have h₄ := Nat.le_of_mul_le_mul_right h₃ (pos _ hq.pos)
  have h₅ := (semi_exact hp hq ha).2
  have h₆ := Nat.le_mul_of_pos_right (mult p q)
    (Nat.gcd_pos_of_pos_left (a q) (pos p hp.pos))
  omega

theorem before_semi (hd : 3 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hl : d ≤ 2^127)
    (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q) : 120 ≤ p ∧ 120 ≤ q := by
  have h₀ := (exact_before hd hu hv ha).2.2.2.2
  have h₁ := (reset_factors hd hu hv ha).2.2.2
  have h₂ : ¬2∣p*q := by omega
  have h₃ : ¬3∣p*q := by
    intro h
    have := (show 4∣a 3 by decide).trans (term_dvd h)
    rw [←he] at this
    omega
  have h₄ (r : ℕ) (hr : r.Prime) (hr' : r∣p*q) : 4 ≤ r := by
    have := hr.two_le
    by_contra! h
    rcases (show r=2 ∨ r=3 by omega) with rfl|rfl <;> contradiction
  norm_num at hl
  refine ⟨semi_large hp hq (by rw [←he];exact h₀.1) (by omega)
    (by norm_num;omega) (h₄ p hp (dvd_mul_right ..)),?_⟩
  exact semi_large hq hp (by rw [mul_comm,←he];exact h₀.1) (by rw [mul_comm];omega)
    (by rw [mul_comm];norm_num;omega) (h₄ q hq (dvd_mul_left ..))

end A211384Edge
#print axioms A211384Edge.semi_exact
#print axioms A211384Edge.semi_large
#print axioms A211384Edge.before_semi
