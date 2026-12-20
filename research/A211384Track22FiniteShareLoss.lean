import A211384Track22FiniteShareGap
import A211384Track22OriginShare

/-!
# Simultaneous divisibility of the share and the earlier loss after removing a factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_at (hp : 1<p) (hq : 1<q) (hx : 0<x) (hi : i∣x) :
    residual (tieAt p x i) (K p (q*x)*b)∣residual (tieShare p q x) b := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  rw [tie_share_pitch hp hq hx,residual_cancel (tie_at_pos (by omega : 0<p) hv)]
  apply share_cancel (u:=tieAt p x i) (v:=Q p x) (tie_at_pos (by omega : 0<p) hv) (q_pos (by omega) hx)
  rw [tieAt,←residual_cancel (positive (Nat.mul_pos (by omega : 0<p) hv)),Nat.mul_comm (a x)]
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hv))).mpr
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hi))
  rw [←quot p x,←Nat.mul_assoc]
  exact Nat.mul_dvd_mul_right ((residual_spec (q_pos (by omega) hx)).mp (Nat.dvd_refl _)) _

theorem share_loss (hp : 1<p) (hq : 0<q) (hx : 0<x) (ht : 0< i)
    (hv : i<x) (hi : i∣x) :
    residual (tieAt p x i) (K p (q*x)*b)∣residual (Q q x) (Q q (p*i)*b) := by
  have hu : a (q*(p*i))∣modulus (p*(q*x)) := by
    rw [Nat.mul_left_comm q p]
    exact ((part_spec ..).mp (Nat.dvd_refl _)) _
      (Nat.mul_pos (by omega) (Nat.mul_pos hq ht))
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hv hq) (by omega))
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hi))
  rw [←pitch hp (Nat.mul_pos hq hx),←quot q x,Nat.mul_left_comm (K p (q*x)),←quot q (p*i)] at hu
  rw [residual_cancel (q_pos hq hx),residual_cancel (tie_at_pos (by omega : 0<p) ht)]
  apply share_cancel (u:=tieAt p x i) (v:=Q q x) (tie_at_pos (by omega : 0<p) ht) (q_pos hq hx)
  rw [tieAt,←residual_cancel (positive (Nat.mul_pos (by omega : 0<p) ht)),Nat.mul_comm (a x)]
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) ht))).mpr
  apply Nat.dvd_of_mul_dvd_mul_left (q_pos hq hx)
  rw [Nat.mul_left_comm]
  have hb := Nat.mul_dvd_mul_right ((residual_spec (q_pos hq hx)).mp
    (Nat.dvd_refl (residual (Q q x) (Q q (p*i))))) (a (p*i))
  rw [Nat.mul_assoc] at hb
  exact Nat.dvd_trans hb (Nat.mul_dvd_mul_left _ hu)

end A211384Rounding
#print axioms A211384Rounding.share_at
#print axioms A211384Rounding.share_loss
