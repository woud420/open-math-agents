import A211384Track22OffsetLEndOdd

/-!
# Two-prime binary endpoints including the prime two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s C : Nat}

/-- For factors 2 and 3 use rows 5 and 3. -/
theorem EndCost.six (he : EndCost 2 3 x C) (h : Prior (2*(2*(3*x))))
    (hx : 100≤x) :
    ∃ d y, x≤3*d ∧ 25*d≤12*y ∧ a y≤C^2*a d := by
  let d := (2*x+4)/5
  have hd : 2*x≤5*d ∧ 5*d≤2*x+4 := by unfold d;omega
  have h₁ := h.end_square (by decide : ¬2∣5)
    (by omega : 1<d) hd.1 (by omega)
  have h₂ := h.end_square (by decide : ¬2∣3) (by omega : 1<x) (Nat.le_refl _) (by omega)
  refine ⟨d,x,by omega,by omega,?_⟩
  have h₃ := Nat.pow_le_pow_left he 2
  rw [Nat.mul_pow,Nat.mul_pow C,Nat.mul_pow (a (2*x))] at h₃
  have h₄ := Nat.mul_le_mul_right (a x^2) (Nat.mul_le_mul h₁ h₂)
  have hp := positive (by omega : 0<2*x)
  have hs := positive (by omega : 0<3*x)
  have ht := Nat.mul_pos (Nat.pow_pos (n:=2) hp) (Nat.pow_pos (n:=2) hs)
  have hh : a x^2≤C^2*(a d*a x) := by
    refine Nat.le_of_mul_le_mul_left ?_ ht
    apply Nat.le_trans h₄
    have he' := Nat.mul_le_mul_left (a d*a x) h₃
    rw [Nat.pow_two (a (2*(2*(3*x))))] at he'
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans he' (Nat.le_of_eq (by ac_rfl)))
  rw [Nat.pow_two,←Nat.mul_assoc] at hh
  have hv := Nat.le_of_mul_le_mul_right hh (positive (by omega : 0<x))
  exact hv

/-- Above five, two odd copies of the binary row leave room for row 3. -/
theorem EndCost.even (he : EndCost 2 s x C) (h : Prior (2*(2*(s*x))))
    (hs : 7≤s) (ho : ¬2∣s) (hx : 100≤x) :
    ∃ d y, x≤3*d ∧ 25*d≤12*y ∧ a y≤C^2*a d := by
  have hh := Nat.mul_le_mul_right x hs
  let d := (s*x+2)/3
  have hd : s*x≤3*d ∧ 3*d≤s*x+2 := by unfold d;omega
  have h₁ : (s-2)*x=s*x-2*x := Nat.sub_mul ..
  have h₂ : (2*s-1)*x=2*(s*x)-x := by rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
  have hu := h.row (by decide : 0<2) (by omega : 0<s-2) (by omega : 1<x)
    (.inr (by omega)) (by omega)
  have hv := h.row (by decide : 0<2) (by omega : 0<2*s-1) (by omega : 1<x)
    (.inr (by omega)) (by omega)
  have hr := tri_disjoint (Nat.le_refl ((s-2)*x))
    (by omega : 2*((s-2)*x)≤(2*s-1)*x) (by omega : (2*s-1)*x≤2*(s*x))
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right (a ((s-2)*x)) (Nat.mul_le_mul hv hu)) hr
  rw [←Nat.pow_two] at h₃
  exact ⟨d,(s-2)*x,by omega,by omega,he.compare (by omega) (by decide) (by omega)
    h₃ (h.end_square (by decide : ¬2∣3) (by omega) hd.1 (by omega))⟩

end A211384Rounding
#print axioms A211384Rounding.EndCost.six
#print axioms A211384Rounding.EndCost.even
