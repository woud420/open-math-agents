import A211384Track22OffsetLEvenPeak
import A211384Track22FourOddRepeat

/-!
# A nonmaximal binary endpoint with two deletion costs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- An upper bound measured against the two remaining divisor terms.
All the multipliers of the large free factor contained in C are fixed. -/
def EndCost (p s x C : Nat) :=
  a (2*(p*(s*x)))*a x≤C*(a (p*x)*a (s*x))

/-- Two disjoint opportunities to pay for p and s bound a long
interval ratio at d. -/
theorem EndCost.compare {s C : Nat} (he : EndCost p s x C)
    (hx : 0<x) (hp : 0<p) (hs : 0<s)
    (h₁ : Q p x^2*a y≤a (2*(p*(s*x))))
    (h₂ : a (s*x)^2≤a (2*(p*(s*x)))*a d) :
    a y≤C^2*a d := by
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ := Nat.mul_le_mul_right (a x^2) h₃
  have h₅ := Nat.pow_le_pow_left he 2
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n:=2)
    (Nat.mul_pos (positive (Nat.mul_pos hp hx)) (positive (Nat.mul_pos hs hx))))
  refine Nat.le_trans ?_ (Nat.le_trans h₄ ?_)
  · rw [←quot p x,Nat.mul_pow,Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)
  have h₆ := Nat.mul_le_mul_left (a d) h₅
  rw [Nat.mul_pow (a _),Nat.mul_pow C] at h₆
  rw [Nat.pow_two (a (2*_))] at h₆
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆
    (Nat.le_of_eq (by ac_rfl)))

/-- Place one square at a rounded starting point. -/
theorem Prior.end_square (h : Prior n) (hm : ¬2∣m) (hd : 1<d)
    (hl : x≤m*d) (hu : m*(m*d)<n) :
    a x^2≤a n*a d := by
  have hp : 0<m := by omega
  have he := h.product hp hp hd (.inl hm) hu
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hl) (term_mono hl))
    (Nat.le_trans he (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt hu))))

/-- Place the other square at an exact multiple of the free factor. -/
theorem Prior.end_repeat (h : Prior n) (hp : ¬2∣p) (hx : 1<x) (hi : 0<i)
    (hd : y≤i*x) (hu : p*(p*(i*x))<n) :
    Q p x^2*a y≤a n := by
  have hp' : 0<p := by omega
  have hh := Nat.le_mul_of_pos_left x hi
  have h₁ := h.row hp' hi hx (.inl hp) (Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ hp') hu)
  have h₂ := h.row hp' hp' (by omega : 1<i*x) (.inl hp) hu
  rw [Nat.pow_two]
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans h₁ h₂) h₁) (term_mono hd)
  rw [Nat.mul_assoc (Q p (p*(i*x))),quot,quot] at h₃
  exact Nat.le_trans h₃ (term_mono (Nat.le_of_lt hu))

end A211384Rounding
#print axioms A211384Rounding.EndCost.compare
#print axioms A211384Rounding.Prior.end_square
#print axioms A211384Rounding.Prior.end_repeat
