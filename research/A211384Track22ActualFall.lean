import A211384Track22ActualLift
import A211384Track22FinitePowerSquareReturn

/-!
# Earlier decreases on a whole interval below an exact product
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem return_eq (h : FirstReturn p j) :
    a (j*p) = a j*a p := by
  have hj := h.large
  have ht := scale_eq h.prime (by omega : 0 < j) h.below
  rw [h.exact,Nat.one_mul] at ht
  rw [← quot j p,← ht]

theorem before_return (h : FirstReturn p j) (hx : 3 ≤ x) (hl : x < j) :
    2*a x*a p ≤ a (x*p) := by
  have hx' := scale_eq h.prime (by omega : 0 < x) (hl.trans h.below)
  rw [← quot x p,← hx']
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h.prior x hx hl))

theorem full_interval (h : FirstReturn p j) (hv : v*z=j)
    (hx : 3 ≤ x) (hl : x < j) (ha : a z ≤ 2*a x)
    (ht : x*p < t*z) (hp : t ≤ p) :
    Q v (t*z) < Q v z := by
  have hj := h.large
  have hz := Nat.pos_of_mul_pos_left (show 0 < v*z by omega)
  have hk : 0 < v := Nat.pos_of_mul_pos_right (show 0 < v*z by omega)
  have hb := before_return h hx hl
  have hh := strict_index ht
  have he : a z*a p < a (t*z) :=
    (Nat.mul_le_mul_right (a p) ha).trans_lt (hb.trans_lt hh)
  have ht' : v*(t*z)=j*t := by rw [Nat.mul_left_comm,hv,Nat.mul_comm]
  apply Nat.lt_of_mul_lt_mul_right (a:=a (t*z))
  rw [quot,ht']
  refine (term_mono (Nat.mul_le_mul_left j hp)).trans_lt ?_
  rw [return_eq h,←hv,←quot v z,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left he (q_pos hk hz)

theorem preceding_interval (h : FirstReturn p j) (hv : v*z=j)
    (hz : 4 ≤ z) (ha : a z ≤ 2*a (z-1))
    (hs : s*z < p) : Q v ((p-s)*z) < Q v z := by
  have hj := h.large
  have hh := Nat.le_mul_of_pos_left z (show 0 < v from
    Nat.pos_of_mul_pos_right (show 0 < v*z by omega))
  refine full_interval h hv (by omega : 3 ≤ z-1) (by omega) ha ?_ (Nat.sub_le ..)
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_comm z p]
  have := Nat.le_mul_of_pos_right p (by omega : 0 < z)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.return_eq
#print axioms A211384Rounding.LastFall.before_return
#print axioms A211384Rounding.LastFall.full_interval
#print axioms A211384Rounding.LastFall.preceding_interval
