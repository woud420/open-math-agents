import A211384Track21Ratio

/-!
# Forcing descent from the multiplier on just one of the two sides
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


theorem First.side_threshold (h : First p q z) (hz : 3≤z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hm : 3*M (p*z)≤a (p*z))
    (hi : 3*beforeLast p z≤a (p*(z-1))) :
    mult q (z-1)< mult q z := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  have h₁ : 2*mult p (q*z)≤ mult p z := by
    apply Nat.le_of_mul_le_mul_right _ (pair_gcd_pos h.hp.pos h.hq.pos (by omega : 0<z))
    have ht := h.swap.transfer_upper
    rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG] at ht
    rw [mul_assoc,mul_comm (mult p (q*z)),←ht,←mul_assoc,mul_comm (mult p z)]
    exact Nat.mul_le_mul_right _ hr
  have h₂ := Nat.mul_le_mul_right (a z) h₁
  rw [←mult_eq p z,mul_assoc] at h₂
  have h₃ := greedy (p*z) (by omega)
  apply h.other_small (by omega) (by omega)
  unfold beforeLast at hi
  rw [block,lost,Nat.sub_mul,←mult_eq]
  omega

theorem narrow_small (hz : 26≤z) (hn : narrow p z) :
    3*beforeLast p z≤a (p*(z-1)) := by
  have hh : 6≤a (z-1) := (by decide : 6≤a 4).trans (increasing.monotone (by omega))
  have h₁ := Nat.mul_le_mul_left (mult p (z-1)) hh
  rw [←mult_eq] at h₁
  unfold narrow at hn
  have h₂ := baseAt_eq (p:=p) (z:=z)
  omega

theorem First.side_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hr : 2*upperG p q z≤factorG p q z)
    (hm : 3*M (p*z)≤a (p*z))
    (hi : 3*beforeLast p z≤a (p*(z-1))) (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  rw [mul_comm p q]
  exact h.swap.from_one_interior hz hc (h.side_threshold (by omega) hr hm hi) hq

theorem First.ratio_residual (h : First p q z)
    (hz : 26≤z) (hc : ¬z.Prime) (he : ¬Earlier (p*q*z))
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z) :
    a z=M z ∧ 2*a (z-1)<a z ∧
    (∀ r k : ℕ, r.Prime → z≠r^k) ∧
    a (p*z)<3*M (p*z) ∧ a (q*z)<3*M (q*z) := by
  obtain ⟨ha,hb,hd⟩ := (h.ratio_descent hz hc hr hp hq).resolve_left (fun h => he h.2)
  refine ⟨ha,hb,hd,?_,?_⟩
  · exact lt_of_not_ge fun hm => he (h.side_descent hz hc hr hm (narrow_small hz hp) hq).2
  have hr' : 2*upperG q p z≤factorG q p z := by
    rwa [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG]
  rw [mul_comm p q] at he
  exact lt_of_not_ge fun hm => he (h.swap.side_descent hz hc hr' hm (narrow_small hz hq) hp).2

end A211384Track20
#print axioms A211384Track20.First.side_threshold
#print axioms A211384Track20.narrow_small
#print axioms A211384Track20.First.side_descent
#print axioms A211384Track20.First.ratio_residual
