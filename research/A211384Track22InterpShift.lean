import A211384Track22SpanPowerTie

/-!
# Even shifts at a doubled prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_window (h : Prior n) (ht : IsPrime t)
    (hx : 1<x) (hl : x<d) (hu : 0<u) (ho : t≠2 ∨ ¬2∣u)
    (hi : u*d<z) (hn : t*z<n) (he : Q t z=Q t x)
    (hh : 2*a (t*z-1)<a (t*z)) :
    2*a (u*d)*Q t d < a z*Q t x ∧ 2*a (u*d)*a x < a z*a d := by
  have hr := ht.large
  have hp := Nat.mul_lt_mul_of_pos_left hi (by omega : 0<t)
  have ha := h.scale ht (by omega : 1<d) hu ho (by omega)
  have hb := Nat.mul_le_mul_right (a (u*d)) ha
  rw [quot] at hb
  have hc := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.le_trans hb (term_mono (by omega : t*(u*d)≤t*z-1)))) hh
  rw [←quot t z,he,Nat.mul_comm (Q t d),←Nat.mul_assoc,Nat.mul_comm (Q t x)] at hc
  have hd := term_mono (Nat.mul_le_mul_left t (Nat.le_of_lt hl))
  rw [←quot t x,←quot t d] at hd
  have hv := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (positive (by omega : 0<x)))
    (by rw [Nat.mul_assoc (a z)];exact Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_right_comm _ (Q t d),←Nat.mul_assoc (a z),Nat.mul_right_comm (a z)] at hv
  exact ⟨hc,Nat.lt_of_mul_lt_mul_right hv⟩

theorem shift_factor (hk : 0<k) (hl : k<r) (hy : 0<y) :
    (r-k)*((r+k)*y)=r*(r*y)-k*(k*y) ∧ (r-k)*((r+k)*y)<r*(r*y) := by
  have hi : (r-k)*(r+k)=r*r-k*k := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k r]
    omega
  rw [←Nat.mul_assoc,hi,Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc]
  have := Nat.mul_pos hk (Nat.mul_pos hk hy)
  have := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<r) hy)
  omega

theorem Prior.even_shift (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hk : 0<k) (hl : k<r) (ho : t≠2 ∨ ¬2∣r-k) (hn : t*r^(j+2)<n)
    (hh : 2*a (t*r^(j+2)-1)<a (t*r^(j+2))) :
    let d := (r+k)*r^j
    let e := r^(j+2)-k*(k*r^j)
    2*a e*Q t d < a (r^(j+2))*Q t (r^(j+1)) ∧
    2*a e*a (r^(j+1)) < a (r^(j+2))*a d := by
  have hx := Nat.one_lt_pow (by omega : j+1≠0) hr.large
  have hy := Nat.pow_pos (n:=j) (by omega : 0<r)
  obtain ⟨ha,hb⟩ := shift_factor hk hl hy
  have hc : r^(j+2)=r*(r^(j+1)) := Nat.pow_succ' ..
  have hd : r*(r^j)=r^(j+1) := (Nat.pow_succ' ..).symm
  rw [hd,←hc] at ha hb
  have hv := Nat.mul_lt_mul_of_pos_right (by omega : r<r+k) hy
  rw [hd] at hv
  have he := h.power_tie hr ht hx (hr.power_cover r (j+1)) (by rwa [←hc]) (by rwa [←hc])
  rw [←hc] at he
  have hi := h.shift_window ht hx hv (by omega : 0<r-k) ho hb hn he hh
  rwa [ha] at hi

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_window
#print axioms A211384Rounding.shift_factor
#print axioms A211384Rounding.Prior.even_shift
