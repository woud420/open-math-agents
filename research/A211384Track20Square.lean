import A211384Track20Stack
import A211384GreedyDoubleGeneral
import A211384GreedyMixedSquare
import A211384GrowthTripleHighFloors

/-!
# Integral losses along all divisors of the predecessor of a prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {c : ℕ}

theorem multiple (hp : p.Prime) (hp₀ : 3≤p) (hd : d∣p-1) :
    a p∣mult p d := by
  have hc : (a p).Coprime (a d) := by
    apply Nat.Coprime.of_dvd_right (term_dvd hd)
    rw [OMA.A211384.prime_increment p hp₀ hp]
    simp
  exact hc.dvd_of_dvd_mul_right (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..))

theorem endpoint (_hp : p.Prime) (hp₀ : 3≤p)
    (hc : a (p*(p-1))=a (p-1)*(a p*c)) :
    mult p (p-1)=a p*c := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<p-1))
  rw [←mult_eq,hc,mul_comm]

/-- On every chain ending at p−1 a strict fall can be taken by one
prime, and its size is at least the entire prime term. -/
theorem loss (hp : p.Prime) (hp₀ : 3≤p) (hd : d∣p-1)
    (hc : a (p*(p-1))=a (p-1)*(a p*c))
    (hh : a p*c< mult p d) :
    ∃ q z, q.Prime ∧ d∣z ∧ q*z∣p-1 ∧
      a p+mult p (q*z)≤ mult p z ∧ mult q (p*z)< mult q z := by
  obtain ⟨v,hv⟩ := hd
  have hv₀ : 0<v := Nat.pos_of_mul_pos_left (by omega : 0<d*v)
  rw [←endpoint hp hp₀ hc,hv] at hh
  obtain ⟨q,r,hq,hr,h⟩ := local_drop hv₀ hh
  rw [mul_comm (d*r)] at h
  have hs : q*(d*r)∣p-1 := by rw [hv,mul_left_comm];exact Nat.mul_dvd_mul_left _ hr
  have hz := (dvd_mul_left (d*r) q).trans hs
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (Nat.dvd_sub (multiple hp hp₀ hz) (multiple hp hp₀ hs))
  have h₁ := Nat.pos_of_dvd_of_pos hz (show 0<p-1 by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right h (pos _ h₁)) (pos _ (Nat.mul_pos hq.pos h₁))
  rw [←mult_eq p (d*r),mul_right_comm,←mult_eq p (q*(d*r))] at h₂
  refine ⟨q,d*r,hq,dvd_mul_right ..,hs,by omega,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*(d*r)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (d*r))
  rw [←mult_eq,mul_right_comm,←mult_eq,mul_left_comm q,mul_comm (a (q*(d*r)))]
  exact h₂

theorem binary_loss (hp : p.Prime) (hp₀ : 5≤p)
    (hc : a (p*(p-1))=a (p-1)*(a p*c))
    (hh : 3*c< mult 2 p) :
    ∃ q z, q.Prime ∧ 2∣z ∧ q*z∣p-1 ∧
      a p+mult p (q*z)≤ mult p z ∧ mult q (p*z)< mult q z := by
  apply loss hp (by omega) (by have := hp.eq_two_or_odd;omega : 2∣p-1) hc
  apply Nat.lt_of_mul_lt_mul_right (a:=a 2)
  rw [←mult_eq,mul_comm p 2,mult_eq 2 p,show a 2=3 by decide,
    show a p*c*3=3*c*a p by ring]
  exact Nat.mul_lt_mul_of_pos_right hh (pos _ hp.pos)

end A211384Track20
#print axioms A211384Track20.multiple
#print axioms A211384Track20.loss
#print axioms A211384Track20.binary_loss
