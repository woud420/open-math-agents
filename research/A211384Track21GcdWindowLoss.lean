import A211384Track21GcdTopLoss

/-!
# Exact interior threshold at arbitrary loss

Let k=a(p z)/M(p z). To force the opposite row to rise, the
part of the interior increment left after subtracting its residue
must fit in ((k−1)Q_p(z)−k Q_p(qz))a(z)/k.
A short interior suffices at loss k/(k−1), even if k>2.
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

theorem First.multiple_rise (h : First p q z) (hz : 3≤z)
    (hk : mult p z=k*pitch p z)
    (hi : k*(mult p (q*z)*a z+t) ≤ (k-1)*a (p*z))
    (hs : a (p*z)≤a (p*(z-1))+M (p*z)+t) :
    mult q (z-1)< mult q z := by
  have hm := h.hp.pos.trans_le (mult_lower (show 0<z by omega) p)
  have hk₀ := Nat.pos_of_mul_pos_right (show 0<k*pitch p z by omega)
  have ht : a (p*z)=k*M (p*z) := by
    rw [mult_eq,hk,mul_assoc,pitch_eq h.hp.one_lt hz]
  have hg := Nat.mul_le_mul_left k hs
  rw [mul_add,mul_add,←ht] at hg
  rw [Nat.sub_mul,one_mul,mul_add] at hi
  have hu := Nat.le_mul_of_pos_left (a (p*z)) hk₀
  have hf := Nat.le_of_mul_le_mul_left (show k*(mult p (q*z)*a z)≤k*a (p*(z-1))
    by omega) hk₀
  apply h.other_small (by omega) (by omega)
  rw [block,lost,Nat.sub_mul,←mult_eq]
  omega

theorem First.multiple_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hk : mult p z=k*pitch p z)
    (hi : k*upperG p q z ≤ (k-1)*factorG p q z)
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (ht : beforeLast p z<d)
    (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have hv := h.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG] at hv
  have hh := Nat.mul_le_mul_right (mult p z) hi
  rw [mul_assoc k,hv,mul_left_comm k,mul_assoc (k-1),mul_left_comm (k-1)] at hh
  have ha := Nat.le_of_mul_le_mul_left hh (pair_gcd_pos h.hp.pos h.hq.pos (by omega : 0<z))
  have hb := Nat.mul_le_mul_right (a z) ha
  rw [mul_assoc k,mul_assoc (k-1),←mult_eq p z] at hb
  rw [mul_comm p q]
  exact h.swap.from_one_interior hz hc
    (h.multiple_rise (by omega) hk (t:=0) (by simpa only [add_zero] using hb)
      (by rw [add_zero];exact block_skip (by omega) h.hp.one_lt hd he ht)) hq

end A211384Track20
#print axioms A211384Track20.First.multiple_rise
#print axioms A211384Track20.First.multiple_descent
