import A211384Track21GcdNarrowLoss

/-!
# Paired estimates for any loss of at least k/(k−1)

Using only the p-side interior, an increase of the opposite multiplier
going back from z to z−1 is smaller than twice its value divided by
a(z−1). No restriction on the size of the primes is needed.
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

theorem First.fraction_pair (h : First p q z) (hz : 3≤z)
    (hr : k*upperG p q z≤(k-1)*factorG p q z) (hk : 2≤k) :
    k*(mult p (z-1)*a (z-1))*mult q (z-1) < (k-1)*(mult p z*a z)*mult q z := by
  have h₀ := (h.earlier (by omega : 1<z-1) (by omega)).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_left (show z-1<z by omega)
      (Nat.mul_pos h.hp.pos h.hq.pos)))
  have h₁ := Nat.mul_lt_mul_of_pos_left h₀
    (Nat.mul_pos (by omega : 0<k) (upperG_pos h.hp.pos h.hq.pos (by omega : 0<z)))
  rw [←upperG_eq h.hp.pos h.hq.pos (by omega),←mul_assoc (k*upperG ..) (upperG ..)] at h₁
  have h₂ := h₁.trans_le (Nat.mul_le_mul_right (pairBase p q z) (Nat.mul_le_mul_right _ hr))
  rw [mul_assoc (k-1),mul_comm (factorG ..) (upperG ..),mul_assoc (k-1),mul_assoc (upperG ..),
    mul_comm (factorG ..) (pairBase ..),←pair_budget,mul_comm k (upperG ..),mul_assoc (upperG ..) k,
    mul_left_comm (k-1) (upperG ..)] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  rw [rowProd,mul_right_comm (mult p (z-1)),←mul_assoc,mult_eq q z,
    mul_comm (mult q z),←mul_assoc (mult p z),←mul_assoc (k-1)] at h₃
  exact h₃

theorem fraction_round (hz : 26≤z) (hp : 1<p) (hw : narrow p z) (hk : 2≤k)
    (hm : k*M (p*z)≤a (p*z)) :
    (k-1)*(mult p z*a z)<k*(baseAt p z*(a (z-1)+2)) := by
  have hl := Nat.le_mul_of_pos_left z (show 0<p by omega)
  have h₀ := greedy (p*z) (by omega)
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left (show z-1<z by omega)
    (show 0<p by omega))
  have h₂ := congrArg (· * a (z-1)) (baseAt_eq (p:=p) (z:=z))
  rw [add_mul,←mult_eq] at h₂
  unfold narrow beforeLast at hw
  have h₃ : a (p*z-1)<baseAt p z*(a (z-1)+2) := by rw [mul_add];omega
  have h₄ := Nat.mul_le_mul_left k h₀
  rw [Nat.mul_sub] at h₄
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left h₃ (by omega : 0<k))
  rw [←mult_eq,Nat.sub_mul,one_mul]
  omega

theorem First.fraction_close (h : First p q z) (hz : 26≤z)
    (hr : k*upperG p q z≤(k-1)*factorG p q z) (hk : 2≤k)
    (hp : narrow p z) (hm : k*M (p*z)≤a (p*z)) :
    mult q (z-1)*a (z-1)< mult q z*(a (z-1)+2) := by
  have hh := h.fraction_pair (by omega) hr hk
  have hu := fraction_round hz h.hp.one_lt hp hk hm
  have hw := Nat.mul_le_mul_right (a (z-1)+2) (show baseAt p z≤ mult p (z-1) from Nat.sub_le ..)
  have h₁ := hh.trans_le (Nat.mul_le_mul_right _
    (hu.le.trans (Nat.mul_le_mul_left _ hw)))
  rw [mul_assoc k,mul_assoc k,mul_assoc (mult p (z-1)),mul_assoc (mult p (z-1)),
    mul_comm (a (z-1)),mul_comm (a (z-1)+2)] at h₁
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h₁)

end A211384Track20
#print axioms A211384Track20.First.fraction_pair
#print axioms A211384Track20.fraction_round
#print axioms A211384Track20.First.fraction_close
