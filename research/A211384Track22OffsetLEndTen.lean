import A211384Track22OffsetLEndEven

/-!
# The exceptional pair of rows 2 and 5
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {C : Nat}

theorem Prior.end_ternary_cube (h : Prior (2*(2*(5*x)))) (hx : 200≤x) :
    Q 2 x ^3*a x≤a (2*(2*(5*x))) := by
  let d := (2*x+2)/3
  have hd : 2*x≤3*d ∧ 3*d≤2*x+2 := by unfold d;omega
  have h₁ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<d)
    (.inl (by decide)) (by omega)
  have h₂ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<3*d)
    (.inl (by decide)) (by omega)
  have hp : Q 2 x≤Q 3 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    have hh := Nat.mul_le_mul_left (Q 3 d) (term_mono (by omega : d≤x))
    rw [quot] at hh
    exact Nat.le_trans (term_mono hd.1) hh
  have hv := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans hp (Nat.le_trans h₁ h₂))
    (Nat.le_trans hp h₁)) (term_mono hd.1)
  rw [Nat.mul_assoc (Q 3 (3*(3*d))),quot,quot] at hv
  rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc _ (Q 2 x),quot]
  exact Nat.le_trans hv (term_mono (by omega))

theorem end_ten_cancel {P W V X U Y : Nat} (hp : 0<P) (hw : 0<W) (hx : 0<X)
    (hu : 0<U) (he : U≤C*P*Y) (hc : P^3*X≤U)
    (hs : Y^2≤U*(W*X)) (hv : W^2*V≤U) : V≤C^4*(P*X) := by
  have h₁ : U≤C^2*P^2*(W*X) := by
    have hh := Nat.pow_le_pow_left he 2
    rw [Nat.pow_two U,Nat.mul_pow,Nat.mul_pow] at hh
    refine Nat.le_of_mul_le_mul_left ?_ hu
    exact Nat.le_trans hh (Nat.le_trans (Nat.mul_le_mul_left _ hs) (Nat.le_of_eq (by ac_rfl)))
  have h₂ : P≤C^2*W := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.pow_pos (n:=2) hp) hx)
    rw [←Nat.mul_assoc,←Nat.pow_succ']
    exact Nat.le_trans hc (Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl)))
  have h₃ : W*V≤C^2*P*(P*X) := by
    refine Nat.le_of_mul_le_mul_right ?_ hw
    rw [Nat.pow_two] at hv
    rw [Nat.pow_two P] at h₁
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv
      (Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl))))
  apply Nat.le_of_mul_le_mul_left _ hw
  exact Nat.le_trans h₃ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂))
    (Nat.le_of_eq (by rw [←Nat.mul_assoc (C^2) (C^2) W,←Nat.pow_add];ac_rfl)))

theorem EndCost.ten (he : EndCost 2 5 x C) (h : Prior (2*(2*(5*x)))) (hx : 200≤x) :
    ∃ d y, x≤3*d ∧ 25*d≤12*y ∧ a y≤C^4*a d := by
  let d := (5*x+2)/3
  let w := (9*x+9)/10
  have hd : 5*x≤3*d ∧ 3*d≤5*x+2 := by unfold d;omega
  have hw : 9*x≤10*w ∧ 10*w≤9*x+9 := by unfold w;omega
  have h₁ := h.end_square (by decide : ¬2∣3) (by omega) hd.1 (by omega)
  have h₂ : a d≤Q 2 w*a x := by
    have hh := Nat.mul_le_mul_left (Q 2 w) (term_mono (by omega : w≤x))
    rw [quot] at hh
    exact Nat.le_trans (term_mono (by omega)) hh
  have hu := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  have hv := h.row (by decide : 0<2) (by decide : 0<11) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  have hr := tri_disjoint (Nat.le_refl (5*w))
    (by omega : 2*(5*w)≤11*w) (by omega : 11*w≤2*(5*x))
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hv hu)) hr
  rw [←Nat.pow_two] at h₃
  have h₄ : a (2*(2*(5*x)))≤C*Q 2 x*a (5*x) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    apply Nat.le_trans he
    rw [Nat.mul_right_comm (C*_)]
    rw [Nat.mul_assoc C,quot,Nat.mul_assoc]
    exact Nat.le_refl _
  refine ⟨2*x,5*w,by omega,by omega,?_⟩
  rw [←quot 2 x]
  exact end_ten_cancel (q_pos (by decide) (by omega : 0<x)) (q_pos (by decide) (by omega : 0<w))
    (positive (by omega)) (positive (by omega)) h₄ (h.end_ternary_cube hx)
    (Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)) h₃

end A211384Rounding
#print axioms A211384Rounding.Prior.end_ternary_cube
#print axioms A211384Rounding.end_ten_cancel
#print axioms A211384Rounding.EndCost.ten
