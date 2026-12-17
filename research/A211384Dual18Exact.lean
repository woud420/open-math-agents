import A211384Dual18Prior

/-!
# Exact identities for two simultaneous deletions

The lcm of the two recovered quotients at the doubled index
is smaller by precisely the gain after accounting for the top quotient.
There is a dual identity for the gcd. Neither needs primality.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


variable {u z X Y U V : ℕ}

def unionRows (d p q : ℕ) :=
  (mult p (d/p)).lcm (mult q (d/q))

def afterUnion (d p q : ℕ) :=
  (mult p (2*(d/p))).lcm (mult q (2*(d/q)))

def sharedRows (d p q : ℕ) :=
  (mult p (d/p)).gcd (mult q (d/q))

def afterShared (d p q : ℕ) :=
  (mult p (2*(d/p))).gcd (mult q (2*(d/q)))

theorem exact_union (hd : 0<d) (hp : p∣d) (hq : q∣d) :
    gain (d/p) (d/q) * afterUnion d p q = mult 2 d * unionRows d p q := by
  have h₁ : mult p (d/p)*a (d/p)=a d := by rw [←mult_eq,Nat.mul_div_cancel' hp]
  have h₂ : mult q (d/q)*a (d/q)=a d := by rw [←mult_eq,Nat.mul_div_cancel' hq]
  have h₃ : mult p (2*(d/p))*a (2*(d/p))=a (2*d) := by
    rw [←mult_eq,mul_left_comm p,Nat.mul_div_cancel' hp]
  have h₄ : mult q (2*(d/q))*a (2*(d/q))=a (2*d) := by
    rw [←mult_eq,mul_left_comm q,Nat.mul_div_cancel' hq]
  have h₅ := A211384Short.Triple.complement (pos _ hd) h₁ h₂
  have h₆ := A211384Short.Triple.complement (pos _ (by omega : 0<2*d)) h₃ h₄
  have h₇ := Nat.pos_of_mul_pos_left (h₁.symm ▸ pos _ hd : 0< mult p (d/p)*a (d/p))
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (a (d/q)) h₇)
  unfold afterUnion unionRows
  rw [mul_comm (gain _ _),mul_assoc,mul_comm (gain _ _),gain_eq,h₆,
    mul_assoc,h₅,←mult_eq]

private theorem other_side (hz : 0<z) (hx : X*x=z) (hy : Y*y=z) :
    X.gcd Y * x.lcm y = z := by
  have hx' := Nat.pos_of_mul_pos_left (hx.symm ▸ hz : 0<X*x)
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left y hx')
  rw [mul_assoc,mul_comm (x.lcm y),Nat.gcd_mul_lcm,←Nat.gcd_mul_right,
    ←mul_assoc X,hx,mul_left_comm Y x y,hy,mul_comm x z,Nat.gcd_mul_left,Nat.gcd_comm]

theorem exact_shared (hd : 0<d) (hp : p∣d) (hq : q∣d) :
    afterShared d p q * mult 2 (d/p) * mult 2 (d/q) =
      mult 2 d * sharedRows d p q * gain (d/p) (d/q) := by
  have h₁ : mult p (d/p)*a (d/p)=a d := by rw [←mult_eq,Nat.mul_div_cancel' hp]
  have h₂ : mult q (d/q)*a (d/q)=a d := by rw [←mult_eq,Nat.mul_div_cancel' hq]
  have h₃ : mult p (2*(d/p))*a (2*(d/p))=a (2*d) := by
    rw [←mult_eq,mul_left_comm p,Nat.mul_div_cancel' hp]
  have h₄ : mult q (2*(d/q))*a (2*(d/q))=a (2*d) := by
    rw [←mult_eq,mul_left_comm q,Nat.mul_div_cancel' hq]
  have h₅ := other_side (pos _ hd) h₁ h₂
  have h₆ := other_side (pos _ (by omega : 0<2*d)) h₃ h₄
  have h₇ := Nat.pos_of_mul_pos_left (h₁.symm ▸ pos _ hd : 0< mult p (d/p)*a (d/p))
  have h₈ := Nat.pos_of_mul_pos_left (h₂.symm ▸ pos _ hd : 0< mult q (d/q)*a (d/q))
  apply Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos h₇ h₈)
  unfold sharedRows afterShared
  have hx : 0<d/p := Nat.div_pos (Nat.le_of_dvd hd hp) (Nat.pos_of_dvd_of_pos hp hd)
  rw [mul_assoc _ (mult 2 (d/p)),mul_assoc _ (mult 2 (d/p)*mult 2 (d/q)),←gain_balance hx,
    mul_left_comm _ (gain _ _),h₆,mul_comm (gain _ _),mul_right_comm _ (gain _ _),
    mul_assoc (mult 2 d),h₅,←mult_eq]

end A211384Dual18
#print axioms A211384Dual18.exact_union
#print axioms A211384Dual18.exact_shared
