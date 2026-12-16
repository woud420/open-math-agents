import A211384TriSixth
import A211384EdgeSemiGcd

/-!
# Bounding the two multipliers at a prime sixth
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m s q r : ℕ}

theorem sixth_prime_bound (hm : 13 ≤ m) (he : a (2*m)=2*a (2*m-1)+1)
    (hp : r.Prime) (hr : 3*r=2*m-1) (ht : mult 2 m=15)
    (hl : mult 2 (m-1) ≤ 7) :
    a (2*m-1)<15*M (2*m-1) ∧ M (2*m-1) ∣ 4*a r ∧
    mult 3 r < 60 ∧ mult 3 r%3=1 := by
  have h₀ := increasing (show m-1 < m by omega)
  have h₁ := Nat.mul_le_mul_right (a (m-1)) hl
  rw [←mult_eq] at h₁
  have h₂ := greedy (2*m-1) (by omega)
  rw [mult_eq 2 m,ht] at he
  rw [show 2*m-1-1=2*(m-1) by omega] at h₂
  have h₃ : a (2*m-1) < 15*M (2*m-1) := by omega
  have h₄ : M (2*m-1) ∣ 4*a r := by
    rw [←hr,show 4=a 3 by decide]
    exact (semi_upper Nat.prime_three hp).trans (Nat.lcm_dvd_mul ..)
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (show 0<4 by decide) (pos _ hp.pos)) h₄
  have h₆ := mult_eq 3 r
  rw [hr] at h₆
  have h₇ := odd_prime_mod hp (by omega)
  have h₈ := even_three (dvd_mul_right 2 m)
  have h₉ := congrArg (· % 3) h₆
  rw [Nat.mul_mod,h₇,mul_one,Nat.mod_mod] at h₉
  refine ⟨h₃,h₄,Nat.lt_of_mul_lt_mul_right (show mult 3 r*a r < 60*a r by omega),?_⟩
  rw [mult_eq 2 m,ht] at h₈
  omega

theorem sixth_at_prime (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) (hmin : ¬Earlier (2*(2*m)))
    (hp : r.Prime) (hr : 3*r=2*m-1) (ht : mult 2 m=15) :
    mult 2 (2*r)=9 ∧ mult 3 (2*r)=13 ∧
    ((mult 2 r=3 ∧ mult 3 r=13) ∨ (mult 2 r=12 ∧ mult 3 r=52)) := by
  obtain ⟨_,ha,_,_,_,_⟩ := five_grid hm hu hv he hq hs h
  obtain ⟨_,_,hw,hy,_⟩ := exact_before (by omega) hu hv he
  have h₀ := increasing (show s < m-1 by omega)
  have h₁ := increasing (show 2*(m-1)<2*m-1 by omega)
  have h₂ := Nat.lt_of_mul_lt_mul_right (show mult 2 (m-1)*a (m-1)<8*a (m-1) by
    rw [←mult_eq];omega)
  obtain ⟨hl,hd,h₃,h₄⟩ := sixth_prime_bound hm he hp hr ht (by omega)
  have h₅ : 3∣mult 2 r := prime_multiple hp (by omega)
  have h₆ : mult 3 (2*r)*mult 2 r=3*mult 3 r := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hp.pos)
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_left_comm 3 2,hr,mult_eq 2 (2*m-1),hw]
  rcases sixth_cases hm hu hv he hq hs h hmin (show 3*(2*r)=2*(2*m-1) by omega)
    with ⟨hh,_⟩|⟨hh,hv'⟩|⟨_,_,hv'⟩
  · omega
  · rw [hv'] at h₆
    exact ⟨hh,hv',by omega⟩
  rw [hv'] at h₆
  have h₇ : mult 3 r=34 := by omega
  have h₈ := mult_eq 3 r
  rw [hr,h₇] at h₈
  have h₉ : 2∣a r := by omega
  have h₁₀ : M (2*m-1) ∣ 2*a r := by
    rw [←hr]
    apply (semi_upper Nat.prime_three hp).trans
    exact Nat.lcm_dvd (Nat.mul_dvd_mul_left 2 h₉) (dvd_mul_left ..)
  have := Nat.le_of_dvd (Nat.mul_pos (show 0<2 by decide) (pos _ hp.pos)) h₁₀
  omega

end A211384Edge
#print axioms A211384Edge.sixth_prime_bound
#print axioms A211384Edge.sixth_at_prime
