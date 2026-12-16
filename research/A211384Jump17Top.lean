import A211384Jump17Three

/-!
# The exact gcd transformation for arbitrary positive bases
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m t : ℕ}

def top (p q d : ℕ) := (mult p (q*d)).gcd (mult q (p*d))

theorem gcd_identity (p q d : ℕ) :
    a (p*q*d)*a d*common p q d = top p q d*(a (p*d)*a (q*d)) := by
  have h₁ : mult p (q*d)*a (q*d) = a (p*q*d) := by rw [←mult_eq,mul_assoc]
  have h₂ : mult q (p*d)*a (p*d) = a (p*q*d) := by rw [←mult_eq,←mul_assoc,mul_comm p]
  have h₃ : top p q d*(a (p*d)*a (q*d)) =
      (a (p*q*d)*a (p*d)).gcd (a (p*q*d)*a (q*d)) := by
    rw [top,←Nat.gcd_mul_right,←mul_assoc,←mul_assoc,h₂,mul_right_comm (mult p (q*d)),h₁]
  rw [h₃,Nat.gcd_mul_left,←common_eq]
  ring

theorem scale_bound (hp : 0<p) (_hq : 0<q) (hd : 0<d)
    (h₁ : a (2*(p*q*d)-2)<2*a (p*q*d))
    (h₂ : K*(a (p*d)*a (q*d))<a (2*(p*q*d)-2)*a d) :
    K*common p q d<2*top p q d ∧ K*mult p d<2*mult p (q*d) := by
  have h₃ := h₂.trans (Nat.mul_lt_mul_of_pos_right h₁ (pos _ hd))
  have h₄ := common_pos hp q hd
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a (p*d)*a (q*d))
    calc
      _ = K*(a (p*d)*a (q*d))*common p q d := by ring
      _ < 2*a (p*q*d)*a d*common p q d := Nat.mul_lt_mul_of_pos_right h₃ h₄
      _ = 2*(a (p*q*d)*a d*common p q d) := by ring
      _ = _ := by rw [gcd_identity];ring
  apply Nat.lt_of_mul_lt_mul_right (a:=a d*a (q*d))
  rw [show K*mult p d*(a d*a (q*d)) = K*((mult p d*a d)*a (q*d)) by ring,←mult_eq]
  exact h₃.trans_eq (by rw [mul_assoc p q d,mult_eq p (q*d)];ring)

end A211384Jump17
#print axioms A211384Jump17.gcd_identity
#print axioms A211384Jump17.scale_bound
