import A211384Track22CofaceOverlap
import A211384Track22OriginCornerRise

/-!
# Any shrinking exceptional factor requires growth of a specific gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_free_eq (hp : 0<p) (hi : 0< i) :
    cofaceFree p (r*i) i=residual (Q p i) (Q r i) := by
  rw [cofaceFree,←quot p i,←quot r i,residual_scale (q_pos hp hi) (positive hi)]

theorem coface_compare (hp : 0<p) (hq : 0<q) (hr : 0<r) (hi : 0< i) :
    cofaceAsk q p (r*i) i=cofaceFree p (q*(r*i)) (q*i) := by
  rw [coface_ask_eq hq hp hr hi,Nat.mul_left_comm q r,
    coface_free_eq hp (Nat.mul_pos hq hi)]

theorem coface_free_transfer (hp : 0<p) (hq : 0<q) (hr : 0<r) (hi : 0< i) :
    cofaceFree p (r*i) i ∣
      lossDiv p q i*cofaceAsk q p (r*i) i*riseNum r q i := by
  rw [coface_free_eq hp hi,coface_ask_eq hq hp hr hi]
  have hv := q_pos hp (Nat.mul_pos hq hi)
  have hw := q_pos hr (Nat.mul_pos hq hi)
  rw [Nat.mul_assoc]
  exact Nat.dvd_trans (residual_route (q_pos hp hi) hv)
    (Nat.mul_dvd_mul_left _ (residual_route hv hw))

theorem coface_free_price (hp : 0<p) (hq : 0<q) (hr : 0<r) (hi : 0< i)
    (hh : Q p i≤Q p (q*i)) :
    cofaceFree p (r*i) i*G p r i≤cofaceAsk q p (r*i) i*G p r (q*i) := by
  rw [coface_free_eq hp hi,coface_ask_eq hq hp hr hi,G,G,residual_mul,residual_mul]
  exact hh

theorem coface_exception (hp : 0<p) (hq : 0<q) (hr : 0<r) (hi : 0< i)
    (hh : Q p i≤Q p (q*i)) (hb : b*cofaceAsk q p (r*i) i<cofaceFree p (r*i) i) :
    b*G p r i<G p r (q*i) := by
  have ht := Nat.mul_lt_mul_of_pos_right hb (Nat.gcd_pos_of_pos_left (Q r i) (q_pos hp hi))
  rw [Nat.mul_right_comm b,Nat.mul_comm _ (cofaceAsk ..)] at ht
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le ht (coface_free_price hp hq hr hi hh))

end A211384Rounding
#print axioms A211384Rounding.coface_free_eq
#print axioms A211384Rounding.coface_compare
#print axioms A211384Rounding.coface_free_transfer
#print axioms A211384Rounding.coface_free_price
#print axioms A211384Rounding.coface_exception
