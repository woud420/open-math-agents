import A211384Track22FourBoundOneFlexPlace

/-!
# Packing the low third through a finite list of flexible placements
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.flex_step (h : Prior n) (hu : 10000≤u) (hz : z=3*u+1) (hf : Q 2 u≤b)
    (hx : 2*z≤x) (hl : 1251≤k ∨ (4*z≤x ∧ 1001≤k)) (hn : k*x<500*n) :
    ∃ y, 2*x≤y ∧ 500*y≤k*x ∧ halfQ z*a x≤b*a y := by
  obtain ⟨i,d,hi,ho,hd,hd',h₁,h₂,h₃⟩ := flex_odd hu hz hx
  have hv : 1000*(i*d)≤k*x := by
    rcases hl with he|⟨he,he'⟩
    · exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ he)
    exact Nat.le_trans (h₃ he) (Nat.mul_le_mul_right _ he')
  have hh := flex_half hu hz hf hd hd'
  have ha := h.scale twoPrime (by omega : 1<d) hi (.inr ho) (by omega)
  refine ⟨2*(i*d),by omega,by omega,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hh (Nat.mul_le_mul_left _ ha))
    (term_mono h₁))
  rw [Nat.mul_assoc,quot]
  exact Nat.le_refl _

theorem Prior.flex_repeat (h : Prior n) (hu : 10000≤u) (hz : z=3*u+1) (hf : Q 2 u≤b)
    (hx : 4*z≤x) (hy : 1001^m*x≤500^m*y) (hn : y<n) :
    halfQ z^m*a x≤b^m*a y := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hy ⊢
    exact term_mono hy
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ 500,Nat.mul_assoc,Nat.mul_assoc] at hy
    have hv : 1001*x≤500*y := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 500≤1001) m)) hy)
        (Nat.pow_pos (by decide : 0<500))
    obtain ⟨w,hw,h₁,h₂⟩ := h.flex_step hu hz hf (by omega) (.inr ⟨hx,Nat.le_refl _⟩)
      (by omega : 1001*x<500*n)
    have h₃ : 1001^m*w≤500^m*y := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<500)
      rw [Nat.mul_left_comm 500,Nat.mul_left_comm 500 (500^m)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ h₁) hy
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ b,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (b^m)]
    exact Nat.mul_le_mul_left _ (ih (by omega) h₃)

theorem Prior.flex_pack (h : Prior n) (hu : 10000≤u) (hz : z=3*u+1) (hf : Q 2 u≤b)
    (hx : 2*z≤x) (hy : 1251*1001^m*x≤500^m*(500*y)) (hn : y<n) :
    halfQ z^(m+1)*a x≤b^(m+1)*a y := by
  rw [Nat.mul_comm 1251,Nat.mul_assoc] at hy
  have hv : 1251*x≤500*y := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 500≤1001) m)) hy)
      (Nat.pow_pos (by decide : 0<500))
  obtain ⟨w,hw,h₁,h₂⟩ := h.flex_step hu hz hf hx (.inl (Nat.le_refl _))
    (by omega : 1251*x<500*n)
  have h₃ : 1001^m*w≤500^m*y := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<500)
    rw [Nat.mul_left_comm 500,Nat.mul_left_comm 500 (500^m)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₁) hy
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ b,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (b^m)]
  exact Nat.mul_le_mul_left _ (h.flex_repeat hu hz hf (by omega) h₃ hn)

end A211384Rounding
#print axioms A211384Rounding.Prior.flex_step
#print axioms A211384Rounding.Prior.flex_repeat
#print axioms A211384Rounding.Prior.flex_pack
