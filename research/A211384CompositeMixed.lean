import A211384CompositeWindow
import A211384CompositeMass

/-!
# A spacing bound at mixed products

If X=a(p)<Z=a(q) are both 1 mod Y and g=gcd(X,Z), then Z/g
exceeds X/g by at least Y. At a unit step with Y=a(d) coming
from a common divisor d of p−1,q−1, a strictly positive excess over
XZ is at least Y times their lcm. Combining the two estimates
gives a(pq) ≥ X(Y+g)(Y+X/g) ≥ X(Y+sqrt X)^2.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

variable {X Z Y A p q d t : ℕ}

theorem lcm_spacing (hx : 0<X) (hxz : X<Z) (hxy : X.Coprime Y)
    (hy : Y∣Z-X) :
    X*(Y+X/X.gcd Z) ≤ X.lcm Z := by
  let g := X.gcd Z
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hx
  have hgx : g∣X := Nat.gcd_dvd_left ..
  have hgz : g∣Z := Nat.gcd_dvd_right ..
  have h₁ := (hxy.of_dvd_left hgx).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hgz hgx) hy
  have h₂ : g*Y ≤ Z-X := Nat.le_of_dvd (by omega) h₁
  apply Nat.le_of_mul_le_mul_left _ hg
  rw [Nat.gcd_mul_lcm,mul_left_comm g X,mul_add,Nat.mul_div_cancel' hgx]
  exact Nat.mul_le_mul_left _ (by omega)

theorem gap_mixed (hx : 0<X) (hxz : X<Z) (hxy : X.Coprime Y)
    (hy : Y∣Z-X) (ha : X*Z+X.lcm Z*Y ≤ A) :
    X*(Y+X.gcd Z)*(Y+X/X.gcd Z) ≤ A := by
  have h₁ := Nat.mul_le_mul_left (Y+X.gcd Z) (lcm_spacing hx hxz hxy hy)
  rw [add_mul Y _ (X.lcm Z),Nat.gcd_mul_lcm,mul_comm Y (X.lcm Z),add_comm _ (X*Z)] at h₁
  rw [mul_comm X, mul_assoc]
  exact h₁.trans ha

theorem gap_sqrt (hx : 0<X) (hxz : X<Z) (hxy : X.Coprime Y)
    (hy : Y∣Z-X) (ha : X*Z+X.lcm Z*Y ≤ A) (ht : t^2≤X) :
    X*(Y+t)^2 ≤ A := by
  let g := X.gcd Z
  let h := X/g
  have he : g*h=X := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₁ : 2*t ≤ g+h := by
    by_contra! hn
    have h₂ := Nat.pow_lt_pow_left hn (by decide : 2≠0)
    have h₃ := sq_nonneg ((g:ℤ)-h)
    have h₄ : 4*g*h ≤ (g+h)^2 := by
      zify
      nlinarith only [h₃]
    nlinarith only [h₄,h₂,he,ht]
  apply le_trans _ (gap_mixed hx hxz hxy hy ha)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left X (show (Y+t)^2 ≤ (Y+g)*(Y+h) by
    nlinarith only [Nat.mul_le_mul_left Y h₁,he,ht])

theorem at_mixed (hp : p.Prime) (hp₃ : 3≤p) (hq : q.Prime) (hpq : p<q)
    (hd : d∣p-1) (hd' : d∣q-1) (hu : a (p*q) = a (p*q-1)+1)
    (hs : a p*a q<a (p*q)) (ht : t^2≤a p) :
    a p*(a d+t)^2 ≤ a (p*q) := by
  have hh := OMA.A211384.prime_increment p hp₃ hp
  have hq₃ := hp₃.trans hpq.le
  have hc := disjoint_terms hh (dvd_refl _) hd
  have hy : a d∣a q-a p := by
    rw [hh,OMA.A211384.prime_increment q hq₃ hq,Nat.add_sub_add_right]
    exact Nat.dvd_sub (term_dvd hd') (term_dvd hd)
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hs) (excess hp hp₃ hq hq₃ hd hd' hu)
  exact gap_sqrt (pos _ hp.pos) (increasing hpq) hc hy (by omega) ht

theorem mixed_sqrt :
    ∀ᶠ q : ℕ in atTop, ∀ Q p : ℕ, 0<Q → Q^1601 ≤ q →
      p.Prime → 3≤p → p<q → q.Prime → q≤Q*p → p-1∣q-1 →
      a (p*q) = a (p*q-1)+1 →
        a p*(a (p-1)+(a p).sqrt)^2 ≤ a (p*q) := by
  filter_upwards [mixed_shifted] with q hw Q p hQ hQ' hp hp₃ hpq hq hqp hd hu
  have h := hw Q p hQ hQ' hp hp₃ hpq.le hq hqp hd hu
  have hx := increasing (show 1<p by omega)
  rw [show a 1=1 by decide] at hx
  exact at_mixed hp hp₃ hq hpq (dvd_refl _) hd hu
    ((Nat.mul_lt_mul_of_pos_right (by omega) (pos _ hq.pos)).trans_le h) (Nat.sqrt_le' _)

end A211384Composite

#print axioms A211384Composite.mixed_sqrt
