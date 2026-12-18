import A211384Odd24All
import A211384GrowthTripleTwinPrime

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

/-- Every earlier jump of a factor of at least 4C causes an adjacent drop
by a factor greater than C throughout the corresponding band. -/
theorem band (_hq : 0<q) (hs : a (edge q)<4*a q)
    (_hi : 2≤ i) (hj : 4*D*a (i-1)≤a i) (hl : q≤k*(i-1)) (hr : k*i≤edge q) :
    D*mult k i< mult k (i-1) := by
  have h₀ := (increasing.monotone hr).trans_lt (hs.trans_le (Nat.mul_le_mul_left _
    (increasing.monotone hl)))
  have h₁ := Nat.mul_le_mul_left (mult k i) hj
  rw [mult_eq k i,mult_eq k (i-1)] at h₀
  have h₂ : 4*(D*mult k i)*a (i-1)<4*mult k (i-1)*a (i-1) := by
    rw [mul_assoc 4 (mult k (i-1)),show 4*(D*mult k i)*a (i-1)=mult k i*(4*D*a (i-1)) by ring]
    exact h₁.trans_lt h₀
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right h₂)

theorem jump : 4*1400*a (35490-1)≤a 35490 := by
  rw [show (35490:ℕ)-1=35489 by decide,←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem prime_scale (hq : 1666666<q) (hs : a (edge q)<4*a q) :
    ∃ p, p.Prime ∧ p%4=3 ∧ q≤p*35489 ∧ p*35490≤edge q ∧
      1400*mult p 35490< mult p 35489 := by
  obtain ⟨p,hp,ho,hl,hr⟩ := shifted_prime (show 24≤q/48000 by omega)
  have ha : q≤p*35489 := by omega
  have hb : p*35490≤edge q := by unfold edge;omega
  have ha' : q≤p*(35490-1) := by rw [show (35490:ℕ)-1=35489 by decide];exact ha
  have h := band (i:=35490) (D:=1400) (k:=p) (by omega) hs (by decide) jump ha' hb
  rw [show (35490:ℕ)-1=35489 by decide] at h
  exact ⟨p,hp,ho,ha,hb,h⟩

theorem prime_fall (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hr : mult 2 (d-1)< mult 2 d) :
    ∃ p, p.Prime ∧ p%4=3 ∧ q≤p*35489 ∧ p*35490≤d-2 ∧
      1400*mult p 35490< mult p 35489 := by
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  have h₀ := bounds hu hp hd hr
  have h₁ := increasing (by unfold edge; omega : edge q<d)
  obtain ⟨p,hp',ho,hl,hb,ht⟩ := prime_scale (by omega : 1666666<q) (by omega)
  exact ⟨p,hp',ho,hl,by unfold edge at hb;omega,ht⟩

end A211384Odd24
#print axioms A211384Odd24.band
#print axioms A211384Odd24.prime_scale
#print axioms A211384Odd24.prime_fall
