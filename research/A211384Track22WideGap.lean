import A211384Track22WideDeficit

/-!
# A lower bound for the mixed difference at a two-prime base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem wide_mixed (hu : v<u) (hv : w<u) (he : u*b=v*w)
    (hd : u∣Nat.lcm (u-v) (u-w)) :
    v+w+Nat.gcd (u-v) (u-w)≤u+b := by
  have ht' := Nat.mul_le_mul_left (Nat.gcd (u-v) (u-w))
    (Nat.le_of_dvd (Nat.lcm_pos (by omega : 0<u-v) (by omega : 0<u-w)) hd)
  rw [Nat.gcd_mul_lcm,Nat.mul_comm _ u] at ht'
  have ha : (u-v)*(u-w)+u*(v+w)=u*(u+b) := by
    rw [Nat.mul_add u u b,he,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,
      Nat.mul_add,Nat.mul_comm v u]
    have := Nat.mul_le_mul_left u (Nat.le_of_lt hv)
    have h₁ := Nat.mul_le_mul_left v (Nat.le_of_lt hv)
    rw [Nat.mul_comm v u] at h₁
    have h₂ := Nat.mul_le_mul_right (u-w) (Nat.le_of_lt hu)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm v u] at h₂
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<u)
  rw [Nat.mul_add u (v+w)]
  omega

theorem FaceCase.first_product (k : FaceCase p q r s x) (h : Peak p q (r*(s*x))) :
    Q p (r*(s*x))*Q p x=Q p (r*x)*Q p (s*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hr := k.left.large
  have hs := k.right.large
  have hi := k.lt
  have hx := k.positive
  have hz := h.base
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<p) (by omega : 0<r*(s*x)))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc p q] at hn
  have ht := lt_index hp (by omega : 0<r*(s*x))
  exact face_row (by omega) (by omega) (by omega)
    (k.base.tie h.before k.left k.right (by omega) hx (by omega)).2.2.1
    (k.first.tie h.before k.left k.right (by omega)
      (Nat.lt_trans hx (lt_index hp (by omega)))
      (by rwa [Nat.mul_left_comm s p,Nat.mul_left_comm r p])).2.2.1

end A211384Rounding
#print axioms A211384Rounding.wide_mixed
#print axioms A211384Rounding.FaceCase.first_product
