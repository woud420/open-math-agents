import A211384Reflect19PrimeGap

/-!
# The common divisor of the predecessor indices in the exceptional case

Suppose a(2d)=2a(d), a(2d)−a(2d−1)=1 and a(d)=2a(d−1)+1.
If 2d−1=pq and r divides both p−1 and q−1, the earlier restriction
3a(2d−1)=4a(2d−2)+3 yields a(r) ∣ 3(g−1).
Here g=gcd(a(p),a(q)). In particular a(r)² is bounded by 12a(p−1)/5.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


theorem edge_modulus (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (h₁ : r∣p-1) (h₂ : r∣q-1) :
    let g := (a p).gcd (a q)
    a r∣3*(g-1) := by
  intro g
  obtain ⟨_,_,hw,_,hz,hz',_⟩ := exact_before hd hu hv ha
  have h₃ : ¬2∣p*q := by omega
  have hp₀ : 3≤p := by
    have := hp.two_le
    have h₄ : ¬2∣p := fun h => h₃ (dvd_mul_of_dvd_left h q)
    omega
  have hq₀ : 3≤q := by
    have := hq.two_le
    have h₄ : ¬2∣q := fun h => h₃ (dvd_mul_of_dvd_right h p)
    omega
  have h₄ : r∣2*d-2 := by
    have h := Nat.dvd_add (dvd_mul_of_dvd_left h₁ q) h₂
    rwa [Nat.sub_mul,one_mul,show p*q-q+(q-1)=2*d-2 by
      have := Nat.le_mul_of_pos_left q hp.pos;omega] at h
  have h₅ := term_dvd h₄
  rw [show 2*d-2=2*(d-1) by omega,mult_eq,hw] at h₅
  have h₇ := (term_dvd h₁).modEq_zero_nat.add_right 1
  have h₈ := (term_dvd h₂).modEq_zero_nat.add_right 1
  rw [←OMA.A211384.prime_increment p hp₀ hp,zero_add] at h₇
  rw [←OMA.A211384.prime_increment q hq₀ hq,zero_add] at h₈
  have h₉ := Nat.gcd_mul_lcm (a p) (a q)
  rw [he] at hz hz'
  rw [←(semi_exact hp hq hz).1,←he] at h₉
  change g*a (2*d-1)=a p*a q at h₉
  have h₁₀ := ((h₇.mul h₈).mul_left 3)
  rw [←h₉,mul_left_comm 3,one_mul] at h₁₀
  have h₁₁ := (h₅.modEq_zero_nat.mul_left 4).add_right 3
  rw [show 4*(3*a (d-1))+3=3*a (2*d-1) by rw [he,hz,hz'];omega,mul_zero,zero_add] at h₁₁
  have h₁₂ := h₁₀.symm.trans (h₁₁.mul_left g)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (pos _ hp.pos)
  obtain hdv := (Nat.modEq_iff_dvd' (show 3≤g*3 by omega)).mp h₁₂
  rwa [show g*3-3=3*(g-1) by omega] at hdv

theorem edge_square (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (h₁ : r∣p-1) (h₂ : r∣q-1) :
    5*(a r)^2+15*a r < 12*a (p-1) := by
  have h₀ := hu.2.2.2.2
  obtain ⟨_,_,hw,_,hz,hz',_⟩ := exact_before hd hu hv ha
  have h₃ := mult_eq 2 d
  rw [hv] at h₃
  have h₄ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  have h₅ : 5*a (2*d-2)<4*a (2*d-1) := by
    rw [show 2*d-2=2*(d-1) by omega,mult_eq,hw]
    omega
  obtain ⟨hg,_,_,hk,_⟩ := all_splits (by omega) h₀ (by omega) h₅ hp hq he
  have h₇ := Nat.le_of_dvd (show 0<3*((a p).gcd (a q)-1) by omega)
    (edge_modulus hd hu hv ha hp hq he h₁ h₂)
  have h₈ : 3≤q := by
    have h₉ : ¬2∣p*q := by omega
    have h₁₀ : ¬2∣q := fun h => h₉ (dvd_mul_of_dvd_right h p)
    have := hq.two_le
    omega
  have h₉ : (a r).Coprime ((a (p-1)).gcd (a q)) :=
    ((show (a (q-1)).Coprime (a q) by rw [OMA.A211384.prime_increment q h₈ hq];simp).of_dvd_left
      (term_dvd h₂)).of_dvd_right (Nat.gcd_dvd_right ..)
  have hp' : 0<p-1 := by have := hp.two_le;omega
  have h₁₀ := Nat.le_of_dvd (pos _ hp') (h₉.mul_dvd_of_dvd_of_dvd
    (term_dvd h₁) (Nat.gcd_dvd_left ..))
  have hh : 5*a r+15<12*(a (p-1)).gcd (a q) := by omega
  have h₁₁ := Nat.mul_lt_mul_of_pos_left hh
    (pos _ (Nat.pos_of_dvd_of_pos h₁ hp'))
  nlinarith only [h₁₀,h₁₁]

end A211384Reflect19
#print axioms A211384Reflect19.edge_modulus
#print axioms A211384Reflect19.edge_square
