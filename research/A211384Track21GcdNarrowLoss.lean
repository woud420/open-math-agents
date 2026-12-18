import A211384Track21GcdBaseRatio

/-!
# Side multipliers at a narrow interior

Write k=a(p z)/M(p z), G,H for the two gcds and A=a(z−1).
The cost of using only a narrow interior, with no primality or common
divisor condition there, is the additive 2H in the threshold
k ((G−H) A−2H) ≥ G A.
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

theorem narrow_sharp (hz : 26≤z) (hn : narrow p z) :
    beforeLast p z*a (z-1)<2*a (p*(z-1)) := by
  have h₀ := baseAt_eq (p:=p) (z:=z)
  unfold narrow at hn
  rw [mult_eq p,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pos _ (by omega))

theorem First.side_cost (h : First p q z) (hz : 3≤z)
    (hx : 0<x) (hb : beforeLast p z*x≤t*a (p*(z-1)))
    (hq : mult q z≤ mult q (z-1)) :
    ((factorG p q z-upperG p q z)*x-t*upperG p q z)*a (p*z) <
      factorG p q z*x*M (p*z) := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  have h₀ := Nat.mul_le_mul_right x (greedy (p*z) (by omega))
  rw [Nat.sub_mul] at h₀
  rw [beforeLast,Nat.sub_mul] at hb
  have h₁ : x*a (p*z)≤x*M (p*z)+(x+t)*a (p*(z-1)) := by
    rw [add_mul,mul_comm x,mul_comm x (M _),mul_comm x]
    omega
  have h₂ := Nat.mul_le_mul_left (factorG p q z) h₁
  rw [mul_add,mul_left_comm _ (x+t),←mul_assoc,←mul_assoc] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_left (h.side_loss hz hq) (by omega : 0<x+t)
  rw [←mul_assoc (x+t) (upperG ..),add_mul x t (upperG ..),mul_comm x (upperG ..),
    add_mul _ _ (a (p*z))] at h₃
  rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
  have h₄ := Nat.mul_pos (Nat.mul_pos (pair_gcd_pos h.hp.pos h.hq.pos
    (by omega : 0<z)) hx) (modulus_pos (by omega : 3≤p*z))
  omega

theorem First.narrow_loss_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hk : a (p*z)=k*M (p*z))
    (hr : factorG p q z*a (z-1)≤
      ((factorG p q z-upperG p q z)*a (z-1)-2*upperG p q z)*k)
    (hp : narrow p z) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  rw [mul_comm p q]
  apply h.swap.from_one_interior hz hc _ hq
  by_contra! hh
  have h₀ := h.side_cost (by omega) (pos _ (by omega)) (narrow_sharp hz hp).le hh
  rw [hk,←mul_assoc] at h₀
  exact hr.not_gt (Nat.lt_of_mul_lt_mul_right h₀)

end A211384Track20
#print axioms A211384Track20.narrow_sharp
#print axioms A211384Track20.First.side_cost
#print axioms A211384Track20.First.narrow_loss_descent
