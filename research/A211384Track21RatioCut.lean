import A211384Track21RatioCrossed

/-!
# Cutting the interior block at any multiple of the base predecessor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem First.cut_rise (h : First p q z) (hz : 3≤z) (hi : i<p*z)
    (hm : 0< m) (hx : i=m*(z-1)) (ho : ¬2∣q ∨ ¬2∣m)
    (hd : d∣M (p*z)) (he : d∣a i)
    (hs : M (p*z)+((a (p*z-1)-a i)/d)*d≤lost p q z*a z) :
    mult q (z-1)< mult q z := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  have hu := greedy (p*z) (by omega)
  apply h.window hi hm (by omega) hx ho
  by_contra! hh
  have h₀ := Nat.dvd_sub (hd.trans (modulus_dvd (show 3≤p*z by omega))) (dvd_add he hd)
  have h₁ : a (p*z)-(a i+M (p*z))≤a (p*z-1)-a i := by omega
  have h₂ := Nat.mul_le_mul_right d (show (a (p*z)-(a i+M (p*z)))/d≤(a (p*z-1)-a i)/d from Nat.div_le_div_right h₁)
  rw [Nat.div_mul_cancel h₀] at h₂
  omega

theorem First.cut_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hi : i<p*z) (hm : 0< m) (hx : i=m*(z-1)) (ho : ¬2∣q ∨ ¬2∣m)
    (hd : d∣M (p*z)) (he : d∣a i)
    (hs : M (p*z)+((a (p*z-1)-a i)/d)*d≤lost p q z*a z) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  rw [mul_comm p q]
  exact h.swap.from_one_interior hz hc (h.cut_rise (by omega) hi hm hx ho hd he hs) hq

theorem First.cut_prime (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hx : p*z-2=m*(z-1)) (ho : ¬2∣q ∨ ¬2∣m)
    (hj : (p*z-1).Prime) (hs : pitch p z≤lost p q z) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*(z-1))
  have hd := hj.eq_two_or_odd.resolve_left (by omega)
  apply h.cut_descent hz hc (by omega : p*z-2<p*z) hm hx ho (d:=a 2) _ _ _ hq
  · exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr ⟨by omega,by omega⟩)
  · exact term_dvd (by omega)
  rw [OMA.A211384.prime_increment _ (by omega) hj,show p*z-1-1=p*z-2 by omega,
    Nat.add_sub_cancel_left,show a 2=3 by decide]
  have hh := Nat.mul_le_mul_right (a z) hs
  rw [pitch_eq h.hp.one_lt (by omega)] at hh
  omega

end A211384Track20
#print axioms A211384Track20.First.cut_rise
#print axioms A211384Track20.First.cut_descent
#print axioms A211384Track20.First.cut_prime
