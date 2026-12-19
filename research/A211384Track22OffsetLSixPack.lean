import A211384Track22OffsetLSixLast

/-!
# Packing five tripling quotients by combining two product inequalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_six_pack (h : Prior n) (ht : 10000≤t) (hn : 106*t<n) (hc : Q 2 t≤b) :
    Q 3 ((t+2)/3)^5*a t≤b^2*a (106*t) := by
  let u := (t+2)/3
  let v := 19*t/10
  have hu : t≤3*u ∧ 3*u≤t+2 := by unfold u;omega
  have hv : 10*v≤19*t ∧ 19*t≤10*v+9 := by unfold v;omega
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=2) (by change 9*(3*u)<n;omega)
  have hb := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=1) (by change 3*(3*u)<n;omega)
  rw [Nat.pow_one] at hb
  have he := h.product (by decide : 0<2) (by decide : 0<5) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have hf := h.product (by decide : 0<5) (by decide : 0<10) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have h₁ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu.1))
    (Nat.le_trans hb (term_mono (by change 3*(3*u)≤2*v;omega)))
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu.1))
    (Nat.le_trans ha (term_mono (by change 9*(3*u)≤5*v;omega)))
  have h₃ := Nat.le_trans (Nat.mul_le_mul h₁ h₂) he
  have h₄ := Nat.mul_le_mul h₂ h₃
  rw [←Nat.mul_assoc (a (5*v)),←Nat.mul_assoc 2 5] at h₄
  have h₅ := Nat.mul_le_mul_right (a t) hc
  rw [quot] at h₅
  have h₆ := Nat.le_trans (term_mono (by omega : v≤2*t)) h₅
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<t)) (n:=2))
  rw [Nat.pow_two (a t),show 5=2+(1+2) by decide,Nat.pow_add,Nat.pow_add _ 1,Nat.pow_one]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl :
    Q 3 u ^ 2 * (Q 3 u * Q 3 u ^ 2)*a t*(a t*a t)=
      Q 3 u^2*a t*(Q 3 u*a t*(Q 3 u^2*a t))))
  apply Nat.le_trans h₄
  apply Nat.le_trans (Nat.mul_le_mul_right _ hf)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (term_mono (by omega : 5*(10*v)≤106*t)) h₆) h₆)
  rw [Nat.pow_two b]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_six_pack
