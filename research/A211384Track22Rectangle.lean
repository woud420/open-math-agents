import A211384Track22TriBound

/-!
# Comparisons at separated indices, with a bounded range of ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


/-- A proposed stronger comparison in which neither ratio has to be an integer. -/
def Rect (x y z w : Nat) := a x*a y≤a w*a z

def Corner (x y z w : Nat) := 1<z ∧ 2*z≤x ∧ 3*z≤y ∧ x*y≤w*z

def ShortCorner (x y z w : Nat) := Corner x y z w ∧ x≤y ∧ x<4*z ∧ y<9*z ∧
  (3*z≤x → y<4*z)

def RectBefore (n : Nat) := ∀ x y z w, Corner x y z w → w<n → Rect x y z w

theorem Rect.symm (h : Rect x y z w) : Rect y x z w := by
  unfold Rect
  rw [Nat.mul_comm (a y)]
  exact h

theorem Rect.compose (h : Rect d y z i) (hh : Rect x i d w) (hi : 0<i)
    (hd : 0<d) : Rect x y z w := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive hd) (positive hi))
  have he := Nat.mul_le_mul h hh
  apply Nat.le_trans _ (Nat.le_trans he _)
  · apply Nat.le_of_eq
    ac_rfl
  apply Nat.le_of_eq
  ac_rfl

theorem Corner.height (h : Corner x y z w) : 3*x≤w ∧ 2*y≤w ∧ 6*z≤w := by
  obtain ⟨hz,hx,hy,hl⟩ := h
  have h₁ := Nat.le_trans (Nat.mul_le_mul_left x hy) hl
  rw [Nat.mul_left_comm x 3,←Nat.mul_assoc] at h₁
  have h₂ := Nat.le_trans (Nat.mul_le_mul_right y hx) hl
  rw [Nat.mul_right_comm 2 z] at h₂
  have hi := Nat.le_of_mul_le_mul_right h₁ (by omega)
  exact ⟨hi,Nat.le_of_mul_le_mul_right h₂ (by omega),by omega⟩

theorem Corner.double (h : Corner x y z w) (hl : 4*z≤x) :
    Corner (2*z) y z (2*y) ∧ Corner x (2*y) (2*z) w ∧ 4*y≤w := by
  obtain ⟨hz,hx,hy,he⟩ := h
  have hu := Nat.le_trans (Nat.mul_le_mul_right y hl) he
  rw [Nat.mul_right_comm] at hu
  refine ⟨⟨hz,Nat.le_refl _,hy,by rw [Nat.mul_right_comm];exact Nat.le_refl _⟩,
    ⟨by omega,by omega,by omega,?_⟩,Nat.le_of_mul_le_mul_right hu (by omega)⟩
  rw [Nat.mul_left_comm x 2,Nat.mul_left_comm w 2]
  exact Nat.mul_le_mul_left _ he

theorem Corner.triple (h : Corner x y z w) (hl : 9*z≤y) :
    Corner x (3*z) z (3*x) ∧ Corner (3*x) y (3*z) w ∧ 9*x≤w := by
  obtain ⟨hz,hx,hy,he⟩ := h
  have hu := Nat.le_trans (Nat.mul_le_mul_left x hl) he
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hu
  refine ⟨⟨hz,hx,Nat.le_refl _,by rw [Nat.mul_left_comm,←Nat.mul_assoc];exact Nat.le_refl _⟩,
    ⟨by omega,by omega,by omega,?_⟩,Nat.le_of_mul_le_mul_right hu (by omega)⟩
  rw [Nat.mul_assoc,Nat.mul_left_comm w 3]
  exact Nat.mul_le_mul_left _ he

end A211384Rounding
#print axioms A211384Rounding.Rect.compose
#print axioms A211384Rounding.Corner.height
#print axioms A211384Rounding.Corner.double
#print axioms A211384Rounding.Corner.triple
