import A211384GreedyReflectedPair

/-!
# Coprime quotients and a common multiple close to one of two endpoints
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem reflected_gcd {U V y z X D : ℕ} (hd : 5≤D) (hx : X=(D+1)*(D-2)+1)
    (hy : y=(D-1)*(X-1)) (hv : X+D<V)
    (h : U.lcm V∣z) (hz : 0<z) (hz' : z<y) :
    U<(D-2)*U.gcd V := by
  have h₀ : y=(D-2)*(X+D) := by
    rw [hy,hx,Nat.add_sub_cancel,show D-1=D-2+1 by omega,show D+1=D-2+3 by omega]
    have h := congrArg (fun t => (D-2)*t) (show D=D-2+2 by omega)
    nlinarith only [h]
  have h₁ := (Nat.le_of_dvd hz h).trans_lt (hz'.trans_le
    (show y≤(D-2)*V by rw [h₀];exact Nat.mul_le_mul_left _ hv.le))
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (Nat.gcd_pos_of_pos_right U (by omega : 0<V))
  rw [Nat.gcd_mul_lcm,←mul_assoc,mul_comm (U.gcd V)] at h₂
  exact Nat.lt_of_mul_lt_mul_right h₂

#print axioms reflected_gcd
end A211384Greedy
