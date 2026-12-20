import A211384Track22FiniteFourPeak

/-!
# A product of three earlier terms on the four exceptional supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_product (h : Prior n) (hx : 0<x) (hn : 210*x≤n)
    (ha : 0<m)
    (hb : a (2*(210*x))*(a (35*x)*a (21*x)*a (15*x)*a m)≤
      a (105*x)*(a (140*x)*a (84*x)*a (60*x)*a (4*m)))
    (hh : a (210*x-1)^3<8*a (2*(210*x))) :
    a (21*x)*a (15*x)*a m<8*a (4*m) := by
  have h₁ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<30*x) (.inr (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 60*x≤2*(30*x)))
    (term_mono (by omega : 84*x≤3*(30*x)))) (Nat.le_trans h₁ (Nat.mul_le_mul
      (term_mono (by omega : 2*(3*(30*x))≤210*x-1)) (term_mono (by omega : 30*x≤35*x))))
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (term_mono (by omega : 105*x≤210*x-1))
    (term_mono (by omega : 140*x≤210*x-1))) h₂
  have h₄ := Nat.mul_lt_mul_of_pos_right hh (positive (Nat.mul_pos (by decide : 0<4) ha))
  apply Nat.lt_of_mul_lt_mul_left (a:=a (2*(210*x))*a (35*x))
  rw [Nat.pow_succ,Nat.pow_two] at h₄
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_le_of_lt hb
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (a (4*m)) h₃) (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₄ (positive (by omega : 0<35*x)))
          (Nat.le_of_eq (by ac_rfl)))))))

theorem Prior.corner_cost (h : Prior n) (hx : 0<x) (hn : 210*x≤n)
    (hc : FourOddSupport 3 5 7 t (210*x)) (ht : 1<t) (hy : 0<y) (he : x=t*y)
    (hf : a (210*x)=modulus (210*x)) (hg : a (2*(210*x))=modulus (2*(210*x)))
    (hh : a (210*x-1)^3<8*a (2*(210*x))) :
    a (21*x)*a (15*x)*a (105*y)<8*a (420*y) := by
  have hv : FourOddSupport 3 5 7 t (105*x) := by
    intro i hi ho hd
    exact hc i hi ho (Nat.dvd_trans hd ⟨2,by omega⟩)
  have hb := hv.consecutive (by decide) (by decide) (by decide) ht (by omega)
    (by omega : 105*x=3*(35*x)) (by omega : 105*x=5*(21*x))
    (by omega : 105*x=7*(15*x)) (by rw [he];ac_rfl : 105*x=t*(105*y))
    (by rwa [show 2*(105*x)=210*x by omega]) (by rwa [show 2*(105*x)=210*x by omega])
  rw [show 2*(105*x)=210*x by omega,show 4*(35*x)=140*x by omega,
    show 4*(21*x)=84*x by omega,show 4*(15*x)=60*x by omega] at hb
  rw [show 420*y=4*(105*y) by omega]
  exact h.corner_product hx hn (by omega) hb hh

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_product
#print axioms A211384Rounding.Prior.corner_cost
