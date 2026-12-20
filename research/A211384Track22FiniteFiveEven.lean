import A211384Track22FiniteCornerLink

/-!
# Pairing two doubling factors at an even modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem even_pair_separate (hs : 2*r≤s) (hu : 2*(s*x)≤u) :
    Q 2 (s*x)*Q 2 (r*x)*a (r*x)≤a u := by
  have h₁ := Nat.mul_le_mul_right x hs
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,quot]
  have ha := Nat.mul_le_mul_left (Q 2 (s*x)) (term_mono h₁)
  rw [quot] at ha
  exact Nat.le_trans ha (term_mono hu)

theorem Prior.even_pair_near (h : Prior n) (hr : 0<r) (hs : r<s) (hx : 0<x)
    (hu : 6*(s*x)≤u) (hn : u<n) :
    Q 2 (s*x)*Q 2 (r*x)*a (r*x)≤a u := by
  have h₁ := Nat.mul_le_mul_right x (Nat.le_of_lt hs)
  have h₂ := Nat.lt_of_lt_of_le (by omega : 1<s) (Nat.le_mul_of_pos_right _ hx)
  have h₃ := h.product (by decide : 0<2) (by decide : 0<3) h₂ (.inr (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<s*x))
  rw [Nat.mul_assoc (Q ..) (Q ..),quot,Nat.mul_right_comm,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(r*x)≤3*(s*x))))
    (Nat.le_trans h₃ (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem Prior.even_pair_middle (h : Prior n) (hr : 0<r) (hs : r<s) (hx : 0<x)
    (hu : 6*(r*x)≤u) (hv : 2*s≤3*r) (hn : u<n) :
    Q 2 (s*x)*Q 2 (r*x)*a (r*x)≤a u := by
  by_cases hl : r*x=1
  · have ht := Nat.le_mul_of_pos_right r hx
    omega
  have h₁ := Nat.mul_le_mul_right x (Nat.le_of_lt hs)
  have h₂ := Nat.mul_pos hr hx
  have h₃ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<r*x) (.inr (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul_right x hv
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₄
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<s*x))
  rw [Nat.mul_assoc (Q ..) (Q ..),quot,Nat.mul_right_comm,quot,Nat.mul_comm (a (2*(s*x)))]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₄))
    (Nat.le_trans h₃ (Nat.mul_le_mul (term_mono (by omega)) (term_mono h₁)))

end A211384Rounding
#print axioms A211384Rounding.even_pair_separate
#print axioms A211384Rounding.Prior.even_pair_near
#print axioms A211384Rounding.Prior.even_pair_middle
