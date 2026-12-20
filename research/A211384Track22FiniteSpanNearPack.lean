import A211384Track22FiniteSpanNearFifth

/-!
# Three doubling quotients with tightly spaced primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_near_cluster (h : Prior n) {j : Nat}
    (hk : 0<k) (hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 2*k≤3*m) (hd : 14*m≤28*x) (hn : 210*x≤n) :
    Q 2 k*Q 2 m*Q 2 j≤a (28*x) := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono hi) (term_mono (by omega : 2*j≤2*m))) h₁
  have h₃ := h.product (by decide : 0<7) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m))
    (term_mono (by omega : 3*(2*m)≤7*m))) (Nat.le_trans h₃
      (Nat.mul_le_mul (term_mono (by omega : 7*(2*m)≤28*x)) (term_mono hm')))
  have h₅ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m)) h₂)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₄))
  apply Nat.le_of_mul_le_mul_right _ (positive hk)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  apply Nat.le_of_mul_le_mul_right _ (positive hj)
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅
    (Nat.le_mul_of_pos_right _ (positive hj)))

theorem Prior.span_near_tight (h : Prior n) {j : Nat}
    (hk : 0<k) (hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 2*k≤3*m) (hd : 10*m≤28*x) (hn : 210*x≤n)
    (ha : 6*j+10≤5*k) (hb : 8*k+20≤28*x) (hc : 12*j+20≤28*x) :
    Q 2 k*Q 2 m*Q 2 j≤a (28*x) := by
  let e := max (4*k) (6*j)+5
  have he : e≤5*k ∧ 2*e≤28*x := by unfold e;omega
  have h₁ := h.span_cover (by decide : 0<3) (by decide : 0<2)
    (by decide) (by omega : 3<2*k) (by omega : 0<2*j) hi (by omega)
    (by unfold e;omega : 2*(2*k)+3*2≤e+1) (by unfold e;omega) (by omega)
  rw [Nat.add_sub_cancel] at h₁
  let y := max ((e+4)/5) m
  have hy : 1<y ∧ y≤k ∧ e≤5*y ∧ m≤y ∧ 10*y≤28*x := by unfold y e;omega
  have h₂ := h.product (by decide : 0<5) (by decide : 0<2)
    hy.1 (.inl (by decide)) (by omega)
  have h₃ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : e≤5*y))
    (term_mono (by omega : 2*m≤2*y))) (Nat.le_trans h₂
      (Nat.mul_le_mul (term_mono (by omega : 5*(2*y)≤28*x)) (term_mono hy.2.1)))
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m)) h₁)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₃))
  apply Nat.le_of_mul_le_mul_right _ (positive hk)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  apply Nat.le_of_mul_le_mul_right _ (positive hj)
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₄
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₄
    (Nat.le_mul_of_pos_right _ (positive hj)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_near_cluster
#print axioms A211384Rounding.Prior.span_near_tight
