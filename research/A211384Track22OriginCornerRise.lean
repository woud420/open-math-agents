import A211384Track22OriginCornerPrice

/-!
# Cancellation of the numerator at one earlier step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def riseNum (p q x : Nat) := residual (Q p (q*x)) (Q p x)

theorem rise_num_terms (hp : 0<p) (hq : 0<q) (hx : 0<x) :
    riseNum p q x=residual (a x*a (p*q*x)) (a (p*x)*a (q*x)) := by
  rw [riseNum,←residual_scale (q_pos hp (Nat.mul_pos hq hx))
    (Nat.mul_pos (positive hx) (positive (Nat.mul_pos hq hx))),
    Nat.mul_left_comm (Q p (q*x)),quot,←Nat.mul_assoc (Q p x),quot,Nat.mul_assoc p q]

theorem rise_num_pos (hp : 0<p) (hq : 0<q) (hx : 0<x) : 0<riseNum p q x :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp (Nat.mul_pos hq hx))

theorem Peak.rise_earlier (h : Peak p q z) (hx : 1<x) (hl : x<z) :
    lossDiv p q x≤riseNum p q x := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hi := h.before p q x h.pair hx (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hp hq))
  unfold lossDiv riseNum residual
  rw [Nat.gcd_comm (Q p (q*x))]
  exact Nat.div_le_div_right hi

theorem rise_num_cut (hp : 0<p) (hq : 0<q) (hr : 0<r) (hx : 0<x) :
    riseNum p q x∣cutNum p q (r*x) x*residual (Q r (p*x)*Q r (q*x)) (Q r x) := by
  have hl := Nat.mul_pos (positive hx) (positive (Nat.mul_pos (Nat.mul_pos hp hq) hx))
  have hg := Nat.mul_pos (q_pos hr (Nat.mul_pos hp hx)) (q_pos hr (Nat.mul_pos hq hx))
  have hc := q_pos hr hx
  rw [rise_num_terms hp hq hx,←residual_scale hl hc]
  apply (residual_spec (Nat.mul_pos hl hc)).mpr
  have hd := (residual_spec hg (v:=Q r x)).mp (Nat.dvd_refl _)
  rw [Nat.mul_right_comm (a x),Nat.mul_comm (a x),quot]
  apply Nat.dvd_trans ((residual_spec (Nat.mul_pos (positive (Nat.mul_pos hr hx))
    (positive (Nat.mul_pos (Nat.mul_pos hp hq) hx))) (v:=a (p*(r*x))*a (q*(r*x)))).mp
      (Nat.dvd_refl _))
  rw [Nat.mul_assoc (cutNum ..)]
  apply Nat.mul_dvd_mul_left
  rw [Nat.mul_left_comm p r,Nat.mul_left_comm q r,←quot r (p*x),←quot r (q*x),
    Nat.mul_mul_mul_comm (Q r (p*x)),Nat.mul_comm (a (p*x)*_),←Nat.mul_assoc (residual ..)]
  exact Nat.mul_dvd_mul_right hd _

end A211384Rounding
#print axioms A211384Rounding.rise_num_terms
#print axioms A211384Rounding.Peak.rise_earlier
#print axioms A211384Rounding.rise_num_cut
