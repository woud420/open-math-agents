import A211384ABCPellUpperSplit
import A211384ABCPellUpperSeparation
import A211384ABCUpperScale

/-!
# Factorization of the upper multiplier

At a large prime cube the integer m has a divisor h supported on
primes congruent to one modulo six. The equations also exclude
nearby m with the same coefficients.
-/

namespace A211384Bridge.UpperPower
open A211384ABC Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000000000000

theorem cube_factors :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
      let X := a p
      let Y := a (p-1)
      let E := a q
      let H := (a (p^2)-X)/(X*Y)
      a (p^2) < mass (a (p^2)*a (p^2-1)) (X*Y) 5 ^ 10000000000000 ∨
      E^20<X^9 ∨
      ∃ m g h t d j I c : ℕ, E+1=m*H ∧ g=m.gcd (r+1) ∧ m=g*h ∧
        r+1=g*t ∧ h.Coprime t ∧ h∣r^2-r+1 ∧ t∣H ∧
        g^1000≤ m^401 ∧ m^599≤h^1000 ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ∣h → ℓ%6=1) ∧ I*c^6 ≡ j [MOD m] ∧
        0<d ∧ 0<j ∧ 0<I ∧ 6*j≠5*d ∧ (∀ z : ℕ, d*I≠z^2) ∧
        j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m ∧
        d*I*c^6+d*d*(2*m+1)=d*(d*((r^3+m)^2+m^2)+j) ∧
        (∀ n s f : ℕ, m<n → j*s^3+4*d*n^2+j=2*d*n^3+(j+d)*n →
          d*I*f^6+d*d*(2*n+1)=d*(d*((s^3+n)^2+n^2)+j) →
          (3*m-2)^11 < (3*n-2)^10) := by
  filter_upwards [cube_scale 6,eventually_ge_atTop 8] with p hc hp₀ hp hu q r hq hpq hr hE X Y E H
  rcases hc hp hu q r hq hpq hr hE with hm|hs|⟨m,N,d,j,I,c,hn,hN,_,hd,hd',hj,hj',hi,hi',
    he,_,_,heq,hsex,hsq,_,_,hht⟩
  · exact .inl hm
  · exact .inr (.inl hs)
  have he' : r^3+1=m*H := by rw [←hE];exact he
  have h₂ : 2∣q-1 := by obtain ⟨w,hw⟩ := hq.odd_of_ne_two (by omega);omega
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd h₂)
  have h₄ : 3∣r^3+2 := by rw [←hE,OMA.A211384.prime_increment q (by omega) hq];omega
  obtain ⟨g,h,t,hg,hm,h₁,hcop,hg',hh,hdiv,ht,hprime,hres⟩ :=
    slope_split hn hN hd hd' hj hj' h₄ he' heq hsex
  have h₅ : N^(960*200)≤ m :=
    (Nat.pow_le_pow_right (show 0<N by omega) (by decide : 960*200≤1000000)).trans hN
  have h₆ := Nat.pow_le_pow_left hg' 200
  have h₇ := Nat.pow_le_pow_left hh 200
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul] at h₆ h₇
  have hm₀ : 0< m := Nat.pos_of_mul_pos_right (show 0< m*H by omega)
  have hne := hht 6 5 (by decide) (by decide) le_rfl (by decide)
  refine .inr (.inr ⟨m,g,h,t,d,j,I,c,he,hg,hm,h₁,hcop,hdiv,ht,?_,?_,hprime,hres,
    hd,hj,hi,hne,hsq,heq,hsex,?_⟩)
  · exact h₆.trans ((Nat.mul_le_mul_right _ h₅).trans_eq (pow_succ' m 400).symm)
  · apply Nat.le_of_mul_le_mul_left _ hm₀
    rw [←pow_succ']
    exact h₇.trans (Nat.mul_le_mul_right _ h₅)
  intro n s f hmn he₁ he₂
  exact slope_separation hn hN hd hd' hj hj' hi hi' hsq hne hmn heq hsex he₁ he₂

#print axioms cube_factors
end A211384Bridge.UpperPower
