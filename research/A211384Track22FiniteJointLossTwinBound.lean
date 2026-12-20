import A211384Track22FiniteJointLossTwinPeel

/-!
# Two copies of the previous term pay for seven deleted rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_twin_pay {y₁ y₂ y₃ y₄ y₅ y₆ y₇ H J K P R T X A B Y : Nat}
    (hH : 0<H) (hJ : 0<J) (hK : 0<K)
    (hy₁ : y₁*H≤A) (hy₂ : y₂*K≤B) (hy₃ : y₃*J≤P) (hy₄ : d*y₄≤J)
    (hy₅ : y₅*R*T≤Y*H) (hy₆ : d*y₆≤K) (hy₇ : d*y₇≤R) (hp : P*T≤Y*X) :
    d^3*(y₁*(y₂*(y₃*(y₄*(y₅*(y₆*y₇))))))*T^2 ≤ (A*B)*(Y^2*X) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hH (Nat.mul_pos hJ hK))
  have hv := Nat.le_trans (Nat.mul_le_mul_left (y₅*T) hy₇)
    (le_trans (le_of_eq (show y₅*T*R=y₅*R*T by ac_rfl)) hy₅)
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hy₁ hy₂) hy₄)
    (Nat.mul_le_mul (Nat.mul_le_mul hy₆ (le_trans (Nat.mul_le_mul_right _ hy₃) hp)) hv)
  exact le_trans (le_of_eq (by ring)) (le_trans h₀ (le_of_eq (by ring)))

theorem Prior.joint_twin_bound (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : JointFloor x 7 e) (ht : e.card≤7) (hd : d≤a (x/11)) :
    d^3*(∏ r∈e,jointCharges x r)*a (6*x)^2 ≤
      (a (5*x)*a (3*x))*(a (15*x-1)^2*a (2*x)) := by
  obtain ⟨y₁,y₂,y₃,y₄,y₅,y₆,y₇,hy₁,hy₂,hy₃,hy₄,hy₅,hy₆,hy₇,hh⟩ := h.joint_twin_peel hn hx he ht
  have hp := (h.joint_peel_price hn hx).1
  have hr : a (4*x)*a (6*x)≤a (15*x-1)*a (2*x) := by
    rw [show 4*x=2*(2*x) by omega,show 6*x=3*(2*x) by omega]
    exact le_trans (h.product (by decide) (by decide) (by omega) (.inr (by decide)) (by omega))
      (Nat.mul_le_mul_right _ (term_mono (by omega)))
  rw [hh]
  have hv : 0<jointH x ∧ 0<jointK x := by unfold jointH jointK;omega
  rw [Nat.mul_comm y₄] at hy₄
  rw [Nat.mul_comm y₆] at hy₆
  rw [Nat.mul_comm y₇] at hy₇
  exact joint_twin_pay (positive hv.1) (positive (by omega)) (positive hv.2)
    hy₁ hy₂ hy₃ (le_trans (Nat.mul_le_mul_right _ (le_trans hd (term_mono (by omega)))) hy₄)
    (le_trans (Nat.mul_le_mul_right _ hy₅) hp)
    (le_trans (Nat.mul_le_mul_right _ (le_trans hd (term_mono (by omega)))) hy₆)
    (le_trans (Nat.mul_le_mul_right _ hd) hy₇) hr

end A211384Rounding
#print axioms A211384Rounding.joint_twin_pay
#print axioms A211384Rounding.Prior.joint_twin_bound
