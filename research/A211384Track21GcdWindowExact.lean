import A211384Track21GcdWindowLoss

/-!
# Every first decrease with a large side multiplier admits the same test

The gcd ratio is strictly larger than one, so k≥G suffices.
There is no lower bound on the loss ratio in this criterion.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem First.large_side_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hk : factorG p q z*M (p*z)≤a (p*z))
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (ht : beforeLast p z<d)
    (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  obtain ⟨k,hk'⟩ := pitch_dvd h.hp.one_lt (by omega : 3≤z)
  rw [mul_comm (pitch ..)] at hk'
  have hh : a (p*z)=k*M (p*z) := by
    rw [mult_eq,hk',mul_assoc,pitch_eq h.hp.one_lt (by omega)]
  rw [hh] at hk
  have hg := Nat.le_of_mul_le_mul_right hk (modulus_pos (by omega : 3≤p*z))
  have hu := h.strict_upperG
  apply h.multiple_descent hz hc hk' _ hd he ht hq
  have hv := Nat.mul_le_mul_left k hu
  rw [Nat.sub_mul,one_mul]
  change k*(upperG p q z+1)≤k*factorG p q z at hv
  rw [Nat.mul_succ] at hv
  omega

theorem First.large_binary_descent (h : First 2 q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hk : factorG 2 q z*M (2*z)≤a (2*z)) (hi : (2*z-1).Prime)
    (hq : narrow q z) :
    Bad z ∧ Earlier (2*q*z) := by
  apply h.large_side_descent hz hc hk (d:=a 2) _ (term_dvd (dvd_mul_right 2 _)) _ hq
  · exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right ..,by omega⟩)
  unfold beforeLast
  rw [OMA.A211384.prime_increment _ (by omega) hi,show 2*z-1-1=2*(z-1) by omega]
  have : a 2=3 := by decide
  omega

end A211384Track20
#print axioms A211384Track20.First.large_side_descent
#print axioms A211384Track20.First.large_binary_descent
