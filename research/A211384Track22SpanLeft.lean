import A211384Track22SpanDivisor

/-!
# A strict doubling across the left block below the semiprime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem square_left_arith (hx : 1<x) (hc : 2*x*x≤y) (hv : 2*y*u<(y+x)*v) :
    2*(u*(x-1))<v*x := by
  have ha := Nat.mul_lt_mul_of_pos_right hv (by omega : 0<x-1)
  have hz : (y+x)*(x-1)≤y*x := by
    rw [Nat.mul_sub_one,Nat.add_mul]
    rw [Nat.mul_assoc] at hc
    omega
  have hh := Nat.mul_le_mul_right v hz
  rw [Nat.mul_right_comm (y+x)] at ha
  have hh' := Nat.lt_of_lt_of_le ha hh
  rw [Nat.mul_right_comm y x v, Nat.mul_assoc y v, Nat.mul_comm 2 y,
    Nat.mul_assoc y, Nat.mul_assoc y, Nat.mul_assoc] at hh'
  exact Nat.lt_of_mul_lt_mul_left hh'


theorem Prior.square_left (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hl : 24≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    2*a (t*(r-1))<a (t*r) := by
  have h₁ := Nat.mul_le_mul_right r hl
  have h₂ : t*(r*r-1)≤t*(r*r)-1 := by rw [Nat.mul_sub_one];have := ht.large;omega
  have hp := positive (by omega : 0<r-1)
  have hr' := prime_step hr (by omega)
  have hm := h.square_predecessor hr hl (Nat.lt_trans (lt_index ht.large (by omega)) hn)
  have hw := step_le (by omega : 3≤r*r)
  have hc : cover r r r := by simpa only [Nat.pow_one] using hr.power_cover r 1
  rw [←pitch hr.large (by omega),modulus_repeated hr (by omega) hc,Nat.one_mul] at hw
  have hd : (r+1)*(r-1)=r*r-1 := by rw [Nat.mul_comm,←Nat.pow_two,←square_split hr.large]
  have h₃ := h.scale ht (by omega : 1<r-1) (by omega : 0<r+1) (.inl ho) (by rw [hd];omega)
  rw [hd] at h₃
  have h₄ := Nat.mul_le_mul_right (a (r*r-1)) h₃
  rw [quot] at h₄
  have h₅ := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (Nat.le_trans h₄ (term_mono h₂))) hh
  rw [←quot t (r*r),he,Nat.mul_comm (Q t (r-1)),←Nat.mul_assoc] at h₅
  have hv := square_left_arith (by omega : 1<a r) hm (Nat.lt_of_lt_of_le h₅
    (Nat.le_trans (Nat.mul_le_mul_left _ hw) (Nat.le_of_eq (Nat.mul_comm ..))))
  rwa [show a r-1=a (r-1) by omega,quot,quot] at hv

theorem Prior.square_inside (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hl : 24≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    10*a (t*(r-1))<9*a (t*r-1) := by
  have hu := h.square_left hr ht hl ho hn he hh
  have hv := Nat.mul_lt_mul_of_pos_left (lt_index hr.large (by omega : 0<r))
    (by have := ht.large;omega : 0<t)
  have := h.step_semi ht hr (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.square_left_arith
#print axioms A211384Rounding.Prior.square_left
#print axioms A211384Rounding.Prior.square_inside
