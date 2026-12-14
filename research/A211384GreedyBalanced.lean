import A211384GreedySplit

/-!
# Coprime divisors of comparable size forced by the quadratic alternative
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem square_factors {u v E : ℕ} (h : u*v=E^2) (hc : u.Coprime v) :
    ∃ r s, u=r^2 ∧ v=s^2 ∧ E=r*s ∧ r.Coprime s := by
  have hh : IsUnit (gcd u v) := by
    rw [show gcd u v=1 from hc.gcd_eq_one]
    exact isUnit_one
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow hh h
  have hh' : IsUnit (gcd v u) := by rw [gcd_comm];exact hh
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow hh' ((mul_comm v u).trans h)
  rw [hr,hs,←mul_pow] at h
  have h₀ : E=r*s := by
    rcases lt_trichotomy E (r*s) with h'|h'|h'
    · exact False.elim ((Nat.pow_lt_pow_left h' (by decide : 2≠0)).ne h.symm)
    · exact h'
    exact False.elim ((Nat.pow_lt_pow_left h' (by decide : 2≠0)).ne h)
  have h₁ : r∣u := by rw [hr];exact dvd_pow_self _ (by decide)
  have h₂ : s∣v := by rw [hs];exact dvd_pow_self _ (by decide)
  exact ⟨r,s,hr,hs,h₀,(hc.of_dvd_left h₁).of_dvd_right h₂⟩

def balanced (E : ℕ) : Prop :=
  ∃ r s, 1<r ∧ r<s ∧ s<2*r ∧ E=r*s ∧ r.Coprime s ∧ 3*s^2+4=3*r^2+4*E

theorem balanced_drop {D E L : ℕ} (hD : D^2=L*E+1) (hL : L+2=D+3*E) (he : 5≤E)
    (hl : 3∣L) (he₃ : E%3=1) (he₂ : E%2=1) : balanced E := by
  obtain ⟨u,v,hu,hv,h,h₀,h₁,h₂,h₃,h₄⟩ := factor_nine hD hL he hl he₃
  have h₅ : 3*v+4=3*u+4*E := by omega
  obtain ⟨r,s,rfl,rfl,h₆,h₇⟩ := square_factors h (coprime_split h h₅ he₂)
  refine ⟨r,s,?_,?_,?_,h₆,h₇,h₅⟩
  · nlinarith
  · nlinarith
  nlinarith

theorem balanced_not_power {E r k : ℕ} (hb : balanced E) (hr : r.Prime) : E≠r^k := by
  obtain ⟨x,y,hx,hy,_,he,hc,_⟩ := hb
  intro h
  have h₀ : x∣r^k := by rw [←h,he];exact dvd_mul_right ..
  have h₁ : y∣r^k := by rw [←h,he];exact dvd_mul_left ..
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp h₀
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp h₁
  have hi' : i≠0 := by rintro rfl;rw [pow_zero] at hi;omega
  have hj' : j≠0 := by rintro rfl;rw [pow_zero] at hj;omega
  apply hr.ne_one
  exact Nat.eq_one_of_dvd_coprimes hc (by rw [hi];exact dvd_pow_self _ hi')
    (by rw [hj];exact dvd_pow_self _ hj')

#print axioms balanced_drop
#print axioms balanced_not_power
end A211384Greedy
