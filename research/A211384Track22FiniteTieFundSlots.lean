import A211384Track22FiniteTieFundWitness

/-!
# A common divisor that pays for all rounding slots
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieShare (p q x : Nat) := residual (G p q x) (C p q x)

theorem tie_share_slots (hp : 1<p) (hq : 1<q) (hx : 0<x) :
    slots p q x+1≤tieShare p q x := by
  have hp' := q_pos (by omega : 0<p) hx
  have hg : 0<G p q x := Nat.gcd_pos_of_pos_left _ hp'
  have hc : 0<C p q x := by
    apply Nat.pos_of_mul_pos_right (b:=L p q x)
    rw [C,Nat.div_mul_cancel (pair_mod hp hq hx)]
    exact modulus_pos _
  have hb := Nat.succ_le_of_lt (show slots p q x<tieShare p q x from by
    apply Nat.lt_of_mul_lt_mul_right (a:=C p q x)
    have hu := Nat.mul_le_mul_left (tieShare p q x) (Nat.gcd_le_right (G p q x) hc)
    unfold tieShare at hu
    rw [residual_mul] at hu
    unfold slots tieShare
    have hl := Nat.div_mul_le_self (G p q x-1) (C p q x)
    omega)
  exact hb

theorem tie_share_dvd (p q x : Nat) :
    tieShare p q x∣Q p x ∧ tieShare p q x∣Q q x :=
  ⟨Nat.dvd_trans (residual_dvd ..) (Nat.gcd_dvd_left ..),
    Nat.dvd_trans (residual_dvd ..) (Nat.gcd_dvd_right ..)⟩

theorem tie_share_formula (hp : 1<p) (hq : 1<q) (hx : 0<x) :
    tieShare p q x=residual (a (p*x)*a (q*x)) (modulus (p*q*x)*a x) := by
  have hg : 0<G p q x := Nat.gcd_pos_of_pos_left _ (q_pos (by omega : 0<p) hx)
  have hl := pair_pos (by omega : 0<p) (by omega : 0<q) hx
  rw [tieShare,←residual_scale hg hl,pair_eq,C,Nat.div_mul_cancel (pair_mod hp hq hx),
    ←residual_scale (Nat.mul_pos (Nat.mul_pos (q_pos (by omega : 0<p) hx)
      (q_pos (by omega : 0<q) hx)) (positive hx)) (positive hx)]
  congr 1
  rw [Nat.mul_assoc (Q p x),quot,Nat.mul_right_comm,quot]

theorem tie_share_swap (p q x : Nat) : tieShare p q x=tieShare q p x := by
  rw [tieShare,tieShare,G,G,Nat.gcd_comm (Q p x),C,C,L,L,
    Nat.mul_comm p q,Nat.lcm_comm]

end A211384Rounding
#print axioms A211384Rounding.tie_share_slots
#print axioms A211384Rounding.tie_share_dvd
#print axioms A211384Rounding.tie_share_formula
#print axioms A211384Rounding.tie_share_swap
