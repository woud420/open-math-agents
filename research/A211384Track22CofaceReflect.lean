import A211384Track22JointProject

/-!
# A square bound below every binary deletion with large opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.binary_reflect (h : Peak p q (2*x)) (hx : 1<x)
    (hp : p≠2) (hq : 5≤q) :
    a (2*x)^2<a (q*x)*a x := by
  have he := h.pair.left.large
  have hv := Nat.mul_le_mul_left p hq
  have hl : 2*(2*p+1)<p*q := by omega
  have hw := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<x)
  rw [Nat.mul_assoc 2,Nat.mul_assoc p] at hw
  have hn := lt_index (by decide : 1<2) (by omega : 0<x)
  have hm := Nat.mul_lt_mul_of_pos_left hn (by omega : 0<p*q)
  rw [Nat.mul_assoc p q x] at hm
  have h₁ := h.before.product (by decide : 0<2) (by omega : 0<2*p+1) hx
    (.inr (by omega)) (Nat.lt_trans hw hm)
  have h₂ := Nat.mul_le_mul_right (a (q*x)) (h.joint_project (by decide) (.inl hp) (by omega))
  rw [quot] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_right (show a (2*((2*p+1)*x))<a (p*(q*x)) by have := gap (Nat.le_of_lt hw);omega) (positive (by omega : 0<x))
  have h₄ : a (2*x)*a (p*(2*x))≤a (2*x)*a ((2*p+1)*x) :=
    Nat.mul_le_mul_left _ (term_mono (by rw [Nat.succ_mul (2*p),Nat.mul_assoc,Nat.mul_left_comm];omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p (2*x))
  rw [Nat.pow_two,←Nat.mul_assoc,quot,Nat.mul_comm (a (p*_)),←Nat.mul_assoc (Q ..)]
  exact Nat.lt_of_le_of_lt (Nat.le_trans h₄ h₁)
    (Nat.lt_of_lt_of_le h₃ (Nat.mul_le_mul_right _ h₂))

end A211384Rounding
#print axioms A211384Rounding.Peak.binary_reflect
