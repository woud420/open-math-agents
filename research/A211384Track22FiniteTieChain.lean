import A211384Track22FiniteTieThirtyStep

/-!
# An amplified earlier modulus outside the original triple support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_interior_end (hx : 3≤x) (hc : ThreePrimesOnly 2 3 5 x)
    (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    a (6*x)*a (10*x)<3*a (12*x-1) := by
  have ht := (tie_thirty_multipliers (by omega) hc hm hu).1
  have hh := small_thirty_rise (by omega) hc hm hu
  have hg := step_le (by omega : 3≤12*x)
  have hp := multiplier_eq (by omega : 0<12*x)
  have := term_mono (by omega : 3≤6*x/5)
  rw [show a 3=4 by decide] at this
  have := Nat.mul_le_mul_right (modulus (12*x)) (by omega : 3≤multiplier (12*x))
  omega

theorem tie_interior_modulus (hx : 3≤x) (hc : ThreePrimesOnly 2 3 5 x)
    (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    ∃ d, 10*x<d ∧ d<12*x ∧ a (6*x)*a (10*x)<d*modulus d := by
  have hh := tie_interior_end (by omega) hc hm hu
  by_contra he
  have hv := small_linear (by omega : 2≤10*x) (by omega : 10*x≤12*x-1)
    (b:=10*x) (c:=a (6*x)*a (10*x)) fun d hd hl => Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt hd))
      (Nat.le_of_not_lt fun ht=>he ⟨d,hd,by omega,ht⟩)
  have hp := Nat.mul_lt_mul_of_pos_left hh (by omega : 0<10*x)
  rw [Nat.mul_left_comm _ 3] at hp
  have hj := Nat.mul_le_mul_right (a (10*x)) (by
    have := above (by omega : 1<6*x)
    omega : 8≤a (6*x))
  have hk := Nat.mul_le_mul_left x hj
  rw [Nat.mul_left_comm x] at hk
  have ht := Nat.mul_le_mul_right (a (6*x)*a (10*x)) (by omega : 12*x-1-10*x≤2*x)
  rw [Nat.mul_assoc] at ht
  simp only [Nat.mul_assoc 10] at hv hp
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_interior_end
#print axioms A211384Rounding.tie_interior_modulus
