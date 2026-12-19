import A211384Track22SpanLeft

/-!
# An exact transfer along the predecessor of a prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem prime_power_neighbors (hr : 1<r) (hx : 1<x) (hd : r-1∣x-1) :
    ∃ d, (r-1)*d=r*x-1 ∧ x<d ∧ (r-1)*(d-x)=x-1 := by
  obtain ⟨u,hu⟩ := hd
  have hv : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<(r-1)*u)
  refine ⟨x+u,?_,by omega,by rwa [Nat.add_sub_cancel_left,eq_comm]⟩
  rw [Nat.mul_add,←hu,Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left x (by omega : 0<r)
  omega

theorem prime_power_minus (hr : 1<r) (k : Nat) : r-1∣r^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Nat.pow_pos (n:=k) (by omega : 0<r)
    have he : r^(k+1)-1=(r-1)*r^k+(r^k-1) := by
      rw [Nat.pow_succ',Nat.sub_mul,Nat.one_mul]
      have := Nat.le_mul_of_pos_left (r^k) (by omega : 0<r)
      omega
    rw [he]
    exact Nat.dvd_add (Nat.dvd_mul_right ..) ih

theorem power_margin (hr : IsPrime r) (hx : 1<x) (hc : cover r r x) :
    a (r*x)≤a (r*x-1)+a x := by
  have hl := lt_index hr.large (by omega : 0<x)
  have he := step_le (by omega : 3≤r*x)
  rwa [←pitch hr.large (by omega),modulus_repeated hr (by omega) hc,Nat.one_mul] at he

theorem Prior.power_transfer (h : Prior n) (ht : IsPrime t) (hx : 1<x)
    (hr : 1<r) (hn : t*(r*x)<n) (he : Q t (r*x)=Q t x)
    (hh : 2*a (t*(r*x)-1)<a (t*(r*x))) (hy : 1<d) (hd : u*d=r*x-1)
    (ho : t≠2 ∨ ¬2∣u) :
    2*a (r*x-1)*Q t d<a (r*x)*Q t x := by
  have h₁ := lt_index hr (by omega : 0<x)
  have h₂ : t*(r*x-1)≤t*(r*x)-1 := by rw [Nat.mul_sub_one];have := ht.large;omega
  have h₃ := h.scale ht hy (by apply Nat.pos_of_mul_pos_right (b:=d);omega) ho
    (by rw [hd];omega)
  rw [hd] at h₃
  have h₄ := Nat.mul_le_mul_right (a (r*x-1)) h₃
  rw [quot] at h₄
  have h₅ := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (Nat.le_trans h₄ (term_mono h₂))) hh
  rwa [←quot t (r*x),he,Nat.mul_comm (Q t d),←Nat.mul_assoc,Nat.mul_comm (Q t x)] at h₅

end A211384Rounding
#print axioms A211384Rounding.prime_power_neighbors
#print axioms A211384Rounding.prime_power_minus
#print axioms A211384Rounding.power_margin
#print axioms A211384Rounding.Prior.power_transfer
