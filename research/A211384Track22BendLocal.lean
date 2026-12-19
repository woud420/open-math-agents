import A211384Track22BendBoth

/-!
# Ratios of deleted quotients when the full side is exactly its modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def deleted (p r x : Nat) := residual (Q p x) (Q r x)

theorem delete_quot (hp : 1<p) (hr : 1<r) (hx : 1<x) :
    deleted p r x*H p r x=Q p (r*x) := by
  have hl : 3≤p*r*x := by have := Nat.mul_le_mul (Nat.mul_le_mul hp hr) hx;omega
  have he : H p r x*L p r x=a (p*r*x) := Nat.div_mul_cancel
    (Nat.dvd_trans (pair_mod hp hr (by omega)) (modulus_dvd hl))
  apply Nat.eq_of_mul_eq_mul_right
    (positive (Nat.mul_pos (by omega : 0<r) (by omega : 0<x)))
  rw [quot,←Nat.mul_assoc p r,←he,Nat.mul_comm (deleted ..),Nat.mul_assoc]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (Q r x)
    (q_pos (by omega : 0<p) (by omega : 0<x)))
  rw [←Nat.mul_assoc,Nat.mul_comm (Nat.gcd ..),deleted,residual_mul]
  rw [←quot r x,←Nat.mul_assoc]
  exact (pair_eq p r x).symm

theorem Prior.delete_upper (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (hx : 1<x) (ho : p≠r) (hl : p*r*x<n) :
    G p r x≤H p r x := by
  have hu := hp.large
  have hv := hr.large
  have hm := h p r x ⟨hp,hr,by omega⟩ hx hl
  rw [←delete_quot hu hv hx] at hm
  have hd := residual_mul (Q p x) (Q r x)
  have he := q_pos (by omega : 0<p) (by omega : 0<x)
  have hh := Nat.pos_of_mul_pos_right (by rw [residual_mul];exact he : 0<residual (Q p x) (Q r x)*Nat.gcd (Q p x) (Q r x))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq hd) hm) hh

end A211384Rounding
#print axioms A211384Rounding.delete_quot
#print axioms A211384Rounding.Prior.delete_upper
