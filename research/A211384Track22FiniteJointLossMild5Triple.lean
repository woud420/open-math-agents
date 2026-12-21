import A211384Track22FiniteJointLossMild5High

/-!
# Handling the pair seven and eleven with a third deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMild5Triple (p q x r t u v : Nat) :=
  a (5*p*(x/t))*a (5*p*(x/u))*a (5*p*(x/v))≤a (p*x-1)^2*a (q*(x/r))

theorem Prior.joint_mild5_triple (h : Prior n) (hx : 0<x) (hn : 7*x≤n)
    (hr : 11∣x) (ht : t∣x) (hu : u∣x) (hv : v∣x)
    (ht' : 17≤t) (hu' : 19≤u) (hv' : 23≤v) :
    JointMild5Triple 7 5 x 11 t u v := by
  have ha := Nat.mul_div_cancel' hr
  have hb := Nat.div_pos (Nat.le_of_dvd hx hr) (by decide : 0<11)
  let w := 5*(x/11)
  have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
    (by unfold w;omega : 1<2*w) (.inl (by decide)) (by unfold w;omega)
  have h₂ := h.product (by decide : 0<2) (by decide : 0<5)
    (by unfold w;omega : 1<w) (.inr (by decide)) (by unfold w;omega)
  have h₃ : a (5*7*(x/u))*a (5*7*(x/v))≤a (7*x-1)*a (2*w) := by
    have hu₁ := joint_mild5_le (p:=7) (m:=2) (k:=3) (q:=5) hx hu hr (by omega)
    have hv₁ := joint_mild5_le (p:=7) (m:=2) (k:=2) (q:=5) hx hv hr (by omega)
    exact le_trans (Nat.mul_le_mul (term_mono hu₁) (term_mono hv₁))
      (le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (by unfold w;omega))))
  have h₄ : a (2*w)*a (5*7*(x/t))≤a (7*x-1)*a w := by
    have ht₁ := joint_mild5_le (p:=7) (m:=1) (k:=5) (q:=5) hx ht hr (by omega)
    rw [Nat.one_mul] at ht₁
    exact le_trans (Nat.mul_le_mul_left _ (term_mono ht₁))
      (le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (by unfold w;omega))))
  unfold JointMild5Triple
  rw [Nat.pow_two,Nat.mul_assoc (a (5*7*(x/t))),Nat.mul_assoc (a (7*x-1))]
  apply le_trans (Nat.mul_le_mul_left _ h₃)
  rw [Nat.mul_left_comm,Nat.mul_comm _ (a (2*w))]
  exact Nat.mul_le_mul_left _ h₄

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild5_triple
