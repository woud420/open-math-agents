import A211384Track22FiniteCofaceTrimBoth

/-!
# Passing a large jump to an interval below the deleted term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.trim_project (h : Prior n) (hp : IsPrime p) (hr : 1<r) (hx : 1<x)
    (hn : p*(r*x)≤n) (ha : TallJump p (r*x)) (he : a (p*(r*x))=modulus (p*(r*x)))
    (hu : 0<u) (hu' : u<p) (ho : ¬2∣u ∨ ¬2∣r) :
    a (r*x-1)*G p r x*a (u*x)<7*faceTrim p (r*x) x*a (p*x) := by
  have hx' := Nat.zero_lt_of_lt hx
  have hr' := Nat.zero_lt_of_lt hr
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.mul_pos hr' hx'
  have hh := Nat.mul_lt_mul_of_pos_right hu' hz
  have hv := h.row hr' hu hx ho.symm (by rw [Nat.mul_left_comm];omega)
  have ht := Nat.mul_le_mul_right (a (u*x)) hv
  rw [quot,Nat.mul_left_comm r u] at ht
  have hv' := Nat.le_trans ht (term_mono (by omega : u*(r*x)≤p*(r*x)-1))
  unfold TallJump at ha
  rw [←he,←quot p (r*x),←quot r x] at ha
  have hd := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hv') ha
  rw [Nat.mul_left_comm (a (r*x-1)),Nat.mul_left_comm (Q p ..),Nat.mul_left_comm 7] at hd
  have hd' := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hd)
    (Nat.gcd_pos_of_pos_left (Q r x) (q_pos hp' hx'))
  rw [←face_trim_mul hp' hz (Nat.dvd_mul_left x r),coface_free_eq hp' hx',
    show 7*(faceTrim p (r*x) x*residual (Q p x) (Q r x)*a x)*Nat.gcd (Q p x) (Q r x)=
      7*faceTrim p (r*x) x*(residual (Q p x) (Q r x)*Nat.gcd (Q p x) (Q r x)*a x) by ac_rfl,
    residual_mul,quot,Nat.mul_right_comm] at hd'
  exact hd'

end A211384Rounding
#print axioms A211384Rounding.Prior.trim_project
