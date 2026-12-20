import A211384Track22FiniteSpanDown

/-!
# Rectangles with one endpoint strictly below the modulus index
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_ceil_max (hk : 0<k) (hm : 0<m)
    (hu : k<u) (hv : 0<v) (hu' : u≤k*w) (hv' : v≤m*w)
    (hh : m*u+k*m≤d) (hl : k*v+k*m≤d) :
    ∃ z, 1<z ∧ z≤w ∧ u≤k*z ∧ v≤m*z ∧ k*(m*z)<d := by
  obtain ⟨i,_,ha,hb⟩ := ceil_mul hk (by omega : 0<u)
  obtain ⟨j,_,hc,hd⟩ := ceil_mul hm hv
  rw [Nat.mul_comm i] at ha hb
  rw [Nat.mul_comm j] at hc hd
  have hi : i ≤ w := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left k he
    rw [Nat.mul_succ] at this
    omega
  have hj : j≤w := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left m he
    rw [Nat.mul_succ] at this
    omega
  have hi' := Nat.lt_of_mul_lt_mul_left (show k*1<k*i by omega)
  by_cases he : i ≤ j
  · refine ⟨j,by omega,hj,Nat.le_trans ha (Nat.mul_le_mul_left k he),hc,?_⟩
    have := Nat.mul_lt_mul_of_pos_left hd hk
    rw [Nat.mul_add] at this
    omega
  refine ⟨i,hi',hi,ha,Nat.le_trans hc (Nat.mul_le_mul_left m (by omega)),?_⟩
  have := Nat.mul_lt_mul_of_pos_left hb hm
  rw [Nat.mul_add,Nat.mul_comm m k,Nat.mul_left_comm m k] at this
  omega

theorem Prior.span_cover (h : Prior n) (hk : 0<k) (hm : 0<m)
    (ho : ¬2∣k ∨ ¬2∣m) (hu : k<u) (hv : 0<v)
    (hu' : u≤k*w) (hv' : v≤m*w)
    (hh : m*u+k*m≤d) (hl : k*v+k*m≤d) (hn : d≤n) :
    a u*a v≤a (d-1)*a w := by
  obtain ⟨z,hz,ha,hb,hc,hd⟩ := span_ceil_max hk hm hu hv hu' hv' hh hl
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hb) (term_mono hc))
    (Nat.le_trans (h.product hk hm hz ho (by omega))
      (Nat.mul_le_mul (term_mono (by omega)) (term_mono ha)))

end A211384Rounding
#print axioms A211384Rounding.span_ceil_max
#print axioms A211384Rounding.Prior.span_cover
