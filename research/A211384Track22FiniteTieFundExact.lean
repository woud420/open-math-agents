import A211384Track22FiniteTieFundNet

/-!
# Exact cost of a deleted source after spending the full top modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieCost (p q x d : Nat) :=
  residual (tieShare p q x) (a (p*x)/a (p*d))

theorem tie_share_pitch (hp : 1<p) (hq : 1<q) (hx : 0<x) :
    tieShare p q x=residual (Q p x) (K p (q*x)) := by
  have hq' := Nat.mul_pos (by omega : 0<q) hx
  rw [tie_share_formula hp hq hx,←quot p x,Nat.mul_right_comm,Nat.mul_assoc p q,
    residual_scale (Nat.mul_pos (q_pos (by omega) hx) (positive hq')) (positive hx)]
  rw [←pitch hp hq',residual_scale (q_pos (by omega) hx) (positive hq')]

theorem tie_cost_exact (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) :
    tieCost p q (r*d) d=residual (Q p d) (Q r d*K p (q*(r*d))) := by
  have hx := Nat.mul_pos (by omega : 0<r) hd
  have hp' := Nat.mul_pos (by omega : 0<p) hd
  rw [tieCost,tie_share_pitch hp hq hx,←residual_cancel (q_pos (by omega) hx),
    Nat.mul_left_comm p r]
  change residual (Q p (r*d)) (K p (q*(r*d))*Q r (p*d))=_
  rw [←residual_scale (q_pos (by omega : 0<p) hx) (q_pos (by omega : 0<r) hd),
    ratio_swap hd,Nat.mul_comm (Q r (p*d)),show K p (q*(r*d))*Q r (p*d)*Q r d=
      Q r d*K p (q*(r*d))*Q r (p*d) by ac_rfl]
  exact residual_scale (q_pos (by omega) hd) (q_pos (by omega) hp')

theorem tie_cost_net (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) :
    tieCost p q (r*d) d∣tieNet p q (r*d) d := by
  have hx := Nat.mul_pos (by omega : 0<r) hd
  have hu := Nat.pos_of_dvd_of_pos (tie_share_dvd p q (r*d)).1 (q_pos (by omega) hx)
  rw [tieCost,Nat.mul_left_comm p r]
  apply (residual_spec hu).mpr
  rw [Nat.mul_comm (tieNet ..)]
  exact tie_net_divides hp hq hr hd

theorem tie_cost_delete (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) :
    tieCost p q (r*d) d∣deleted p r d := by
  rw [tie_cost_exact hp hq hr hd,residual_cancel (q_pos (by omega) hd)]
  exact residual_dvd ..

end A211384Rounding
#print axioms A211384Rounding.tie_share_pitch
#print axioms A211384Rounding.tie_cost_exact
#print axioms A211384Rounding.tie_cost_net
#print axioms A211384Rounding.tie_cost_delete
