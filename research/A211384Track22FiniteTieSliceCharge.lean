import A211384Track22FiniteTieSliceActive

/-!
# Refining the greedy loss by both the endpoint pitch and the local modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieNew (p q x i : Nat) :=
  residual (a (p*i)) (Nat.lcm (K p (q*x)*a x) (modulus (p*i)))

theorem tie_new_dvd (hp : 0<p) (hi : 0< i) :
    tieNew p q x i∣multiplier (p*i) ∧
    tieNew p q x i∣residual (a (p*i)) (K p (q*x)*a x) := by
  have ht := Nat.mul_pos hp hi
  have hh := positive ht
  constructor
  · apply (residual_spec hh).mpr
    exact Nat.dvd_trans (by rw [multiplier_eq ht] :
      a (p*i)∣multiplier (p*i)*modulus (p*i))
      (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..))
  apply (residual_spec hh).mpr
  exact Nat.dvd_trans ((residual_spec hh).mp (Nat.dvd_refl _))
    (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..))

theorem tie_new_share (hp : 1<p) (hq : 1<q) (hx : 0<x) (hi : i∣x) :
    tieNew p q x i∣tieShare p q x := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  apply Nat.dvd_trans (tie_new_dvd (by omega : 0<p) hv).2
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hv))).mpr
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hi))
  rw [tie_share_pitch hp hq hx,←quot p x,←Nat.mul_assoc]
  exact Nat.mul_dvd_mul_right ((residual_spec (q_pos (by omega) hx)).mp (Nat.dvd_refl _)) _

theorem tie_new_loss (hp : 1<p) (hq : 0<q) (hx : 0<x) (ht : 0< i)
    (hv : i<x) (hi : i∣x) :
    tieNew p q x i∣residual (Q q x) (Q q (p*i)) := by
  have hu : a (q*(p*i))∣modulus (p*(q*x)) := by
    rw [Nat.mul_left_comm q p]
    exact ((part_spec ..).mp (Nat.dvd_refl _)) _
      (Nat.mul_pos (by omega) (Nat.mul_pos hq ht))
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hv hq) (by omega))
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hi))
  rw [←pitch hp (Nat.mul_pos hq hx),←quot q x,Nat.mul_left_comm (K p (q*x)),←quot q (p*i)] at hu
  apply Nat.dvd_trans (tie_new_dvd (by omega : 0<p) ht).2
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) ht))).mpr
  apply Nat.dvd_of_mul_dvd_mul_left (q_pos hq hx)
  rw [Nat.mul_left_comm]
  have hb := Nat.mul_dvd_mul_right ((residual_spec (q_pos hq hx)).mp
    (Nat.dvd_refl (residual (Q q x) (Q q (p*i))))) (a (p*i))
  rw [Nat.mul_assoc] at hb
  exact Nat.dvd_trans hb (Nat.mul_dvd_mul_left _ hu)

end A211384Rounding
#print axioms A211384Rounding.tie_new_dvd
#print axioms A211384Rounding.tie_new_share
#print axioms A211384Rounding.tie_new_loss
