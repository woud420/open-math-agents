import A211384TripleSplitUniform

/-!
# Every recovered quotient has two coprime divisors at least twelve
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r : ℕ}

theorem coprime_divisors (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h₁ : p ≠ q) (h₂ : p ≠ r) (hv : mult 2 (p*q*r)=2)
    (he : ¬Decrease (2*(p*q*r))) (i : ℕ) :
    12 ≤ cost p q r ∧ 12 ≤ cost p r q ∧ (cost p q r).Coprime (cost p r q) ∧
      cost p q r * cost p r q ∣ lowerTerms p (q*r) i := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hw := double_floor (small he) (show 500≤p*q*r-1 by omega) (by omega)
  have hb {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hne : p≠x)
      (ht : p*x*y=p*q*r) :
      12 ≤ cost p x y ∧ cost p x y ∣ lowerTerms p (x*y) i := by
    have hv' : mult 2 (p*x*y)=2 := by rwa [ht]
    have he' : ¬Decrease (2*(p*x*y)) := by rwa [ht]
    rw [←gcd_rows hp hx hy hv' (by rw [ht];omega) i 0]
    refine ⟨?_,Nat.gcd_dvd_left ..⟩
    rcases lt_or_gt_of_ne hne with h|h
    · exact all_gcd hp hx hy h hv' he' i 0
    rw [Nat.gcd_comm]
    rw [mul_comm p x] at hv' he'
    exact all_gcd hx hp hy h hv' he' 0 i
  obtain ⟨hx,hxd⟩ := hb hq hr h₁ rfl
  obtain ⟨hy,hyd⟩ := hb hr hq h₂ (mul_right_comm ..)
  rw [mul_comm r q] at hyd
  have hc := cost_coprime hp hq hr
  exact ⟨hx,hy,hc,hc.mul_dvd_of_dvd_of_dvd hxd hyd⟩

theorem not_power (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h₁ : p ≠ q) (h₂ : p ≠ r) (hv : mult 2 (p*q*r)=2)
    (he : ¬Decrease (2*(p*q*r))) (i : ℕ) : ¬ IsPrimePow (lowerTerms p (q*r) i) := by
  intro h
  obtain ⟨hx,hy,hc,hd⟩ := coprime_divisors hp hq hr h₁ h₂ hv he i
  obtain ⟨u,hu,hdu⟩ := Nat.exists_prime_and_dvd (show cost p q r ≠ 1 by omega)
  obtain ⟨v,hv,hdv⟩ := Nat.exists_prime_and_dvd (show cost p r q ≠ 1 by omega)
  have hu' := hdu.trans ((dvd_mul_right ..).trans hd)
  have hv' := hdv.trans ((dvd_mul_left ..).trans hd)
  have h₀ := (isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hu,hu'⟩ ⟨hv,hv'⟩
  subst v
  have hs := Nat.dvd_gcd hdu hdv
  rw [hc.gcd_eq_one] at hs
  exact hu.ne_one (Nat.eq_one_of_dvd_one hs)

end Triple

end A211384Short
#print axioms A211384Short.Triple.coprime_divisors
#print axioms A211384Short.Triple.not_power
