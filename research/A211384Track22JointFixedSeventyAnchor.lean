import A211384Track22JointFixedSeventyMiddle

/-!
# Two overlapping estimates from a single tripling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- With v=ceil(t/3), a quotient of ratio three is available inside
the placements starting at 9v. -/
theorem Prior.seventy_anchor (h : Prior n) (ht : 10000≤t) (hv : v=(t+2)/3)
    (hn : 142*t<n) (hc : Q 2 t≤b) :
    Q 3 v*a t≤a (9*v) ∧ Q 3 v^2*a t≤a (27*v) ∧
    Q 3 v^3*a t≤b*a (56*v) := by
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<v)
    (by decide : 0<3) (m:=2) (by change 9*(3*v)<n;omega)
  have hb := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<v)
    (by decide : 0<3) (m:=1) (by change 3*(3*v)<n;omega)
  rw [Nat.pow_one] at hb
  have h₁ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤3*v))) hb
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤3*v))) ha
  rw [←Nat.mul_assoc (3^_) 3] at h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  let i := (11*v+1)/2
  have hi : 11*v≤2*i ∧ 2*i≤11*v+1 := by unfold i;omega
  have h₃ := h.product (by decide : 0<2) (by decide : 0<5)
    (by omega : 1< i) (.inr (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul_right (a t) hc
  rw [quot] at h₄
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.pow_succ' (m:=Q 3 v),Nat.mul_assoc _ (Q 3 v^2),
    Nat.mul_right_comm (Q 3 v),Nat.mul_comm b,Nat.mul_assoc _ b]
  apply Nat.le_trans (Nat.mul_le_mul h₁ h₂)
  apply Nat.le_trans (Nat.mul_le_mul (term_mono (by change 9*v≤2*i;omega))
    (term_mono (by change 27*v≤5*i;omega)))
  exact Nat.le_trans h₃ (Nat.mul_le_mul (term_mono (by omega))
    (Nat.le_trans (term_mono (by omega)) h₄))

theorem Prior.seventy_lower (h : Prior n) (ht : 10000≤t) (hv : v=(t+2)/3)
    (hn : 142*t<n) (hc : Q 2 t≤b) :
    Q 3 v^3*a t^2≤a (22*v)^2 := by
  have h₁ := (h.seventy_anchor ht hv hn hc).1
  let i := (3*v+1)/2
  have hi : 3*v≤2*i ∧ 2*i≤3*v+1 := by unfold i;omega
  have h₂ := h.product (by decide : 0<2) (by decide : 0<7)
    (by omega : 1< i) (.inr (by decide)) (by omega)
  have h₃ := h.product (by decide : 0<2) (by decide : 0<11)
    (by omega : 1<v) (.inr (by decide)) (by omega)
  have h₄ : a (3*v)*(Q 3 v*a t)≤a (22*v)*a (2*v) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 3*v≤2*i))
      (Nat.le_trans h₁ (term_mono (by omega : 9*v≤7*i))))
    exact Nat.le_trans h₂ (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
  have h₅ : a (2*v)*(Q 3 v*a t)≤a (22*v)*a v := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h₁
      (term_mono (by omega : 9*v≤11*v))))
    rw [←Nat.mul_assoc 2 11] at h₃
    exact h₃
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v))
  rw [Nat.pow_succ' (m:=Q 3 v),Nat.mul_right_comm,Nat.mul_right_comm _ (Q 3 v^2),
    quot, Nat.mul_assoc,←Nat.mul_pow,Nat.pow_two,Nat.pow_two]
  rw [←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₄)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h₅

end A211384Rounding
#print axioms A211384Rounding.Prior.seventy_anchor
#print axioms A211384Rounding.Prior.seventy_lower
