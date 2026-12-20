import A211384Track22FiniteTieWeightedShape

/-!
# The exceptional support disappears after one more reduction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_once (h : Prior n)
    (hy : 0<y) (hc : OddSupport 3 5 7 y)
    (hd : 210*y≤2*u) (he : 5*(210*y)≤6*v) (hn : v<n)
    (hu : a u*a v<Q 2 (15*x)*(210*y)*modulus (210*y))
    (hd' : 210*k≤42*y) (hl : 35*y<210*k) (hc' : OddSupport 3 5 7 k)
    (hw : TiePaid n (210*k) x)
    (hu' : a (21*y)*a (35*y)<Q 2 (15*x)*(210*y)*(210*k)*modulus (210*k)) : False := by
  have hi := h.ratio_once hy hc hd he hn hu (by omega) hc' hd' hu'
  have h₁ := hw.1.1 (21*k) (by omega) (by omega)
  have h₂ := hw.1.1 (35*k) (by omega) (by omega)
  have h₃ := Nat.le_trans (by omega : 210*y≤6*(210*k))
    (Nat.mul_le_mul_left 6 (Nat.le_self_pow (by decide : 2≠0) (210*k)))
  have h₄ := Nat.mul_le_mul_right (210*k) (by omega : 210*y≤6*(210*k))
  rw [Nat.mul_assoc 6,←Nat.pow_two] at h₄
  have h₅ := Nat.le_trans (Nat.mul_le_mul_left (Q 2 (15*x)) h₃) h₁
  have h₆ := Nat.le_trans (Nat.mul_le_mul_left (Q 2 (15*x)) h₄) h₂
  rw [←Nat.mul_assoc] at h₆
  exact Nat.not_lt_of_ge (Nat.mul_le_mul h₅ h₆) hi

theorem Prior.tie_weight_down (h : Prior n)
    (hy : 0<y) (hc : OddSupport 3 5 7 y)
    (hd : 210*y≤2*u) (he : 5*(210*y)≤6*v) (hn : v<n)
    (hu : a u*a v<Q 2 (15*x)*(210*y)*modulus (210*y))
    (hw : ∀ j, 35*y≤j → j≤42*y → TiePaid n j x) :
    ∃ j, 35*y<j ∧ j≤42*y ∧ SpanOdd j ∧
      a (21*y)*a (35*y)<Q 2 (15*x)*(210*y)*j*modulus j := by
  have hh := h.ratio_last hy hc hd he hn hu
  have h₀ := (hw (35*y) (Nat.le_refl _) (by omega)).1.1 (21*y) (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_left (35*y) (by omega : 6≤35*y)
  rw [Nat.mul_comm _ 6,←Nat.pow_two] at h₁
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left (Q 2 (15*x))
    (Nat.mul_le_mul_left 6 (by omega : 210*y≤(35*y)^2))) h₀
  rw [Nat.mul_left_comm] at h₂
  obtain ⟨j,hj,hj',hj''⟩ := lane_modulus (by omega) (by omega) h₂ (by omega)
    (Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2))))
  have h₃ := Nat.mul_le_mul_right j (by omega : 210*y≤6*j)
  rw [Nat.mul_assoc 6,←Nat.pow_two] at h₃
  have h₄ := Nat.mul_le_mul_left (Q 2 (15*x)) h₃
  rw [←Nat.mul_assoc] at h₄
  have h₅ := hw j (Nat.le_of_lt hj) hj'
  have h₆ := Nat.lt_of_lt_of_le hj'' (Nat.mul_le_mul_right _ h₄)
  refine ⟨j,hj,hj',?_,hj''⟩
  rcases h.tie_weight_shape (by omega) (by omega) (by omega) (by omega) h₅ h₆ with
    ho|⟨k,rfl,_,hk⟩
  · exact ho
  exact False.elim (h.tie_weight_once hy hc hd he hn hu hj' hj hk h₅ hj'')

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_once
#print axioms A211384Rounding.Prior.tie_weight_down
