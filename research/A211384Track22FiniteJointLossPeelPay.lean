import A211384Track22FiniteJointLossPeelSix

/-!
# The six intervals pay for the cubic comparison forced by a binary pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

theorem Prior.joint_peel_price (h : Prior n) (hn : 15*x≤n) (hx : 100≤x) :
    a (2*jointH x)*a (6*x)≤a (15*x-1)*a (jointH x) ∧
    a (2*jointJ x)*a (6*x)≤a (15*x-1)*a (jointJ x) := by
  have hh : 1<jointH x ∧ 6*x≤5*jointH x ∧ 2*(5*jointH x)≤15*x-1 ∧
      1<jointJ x ∧ 6*x≤15*jointJ x ∧ 2*(15*jointJ x)≤15*x-1 := by
    unfold jointH jointJ
    omega
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hh
  constructor
  · exact le_trans (Nat.mul_le_mul_left _ (term_mono hb))
      (le_trans (h.product (by decide) (by decide) ha (.inr (by decide)) (by omega))
        (Nat.mul_le_mul_right _ (term_mono hc)))
  exact le_trans (Nat.mul_le_mul_left _ (term_mono he))
    (le_trans (h.product (by decide) (by decide) hd (.inr (by decide)) (by omega))
      (Nat.mul_le_mul_right _ (term_mono hf)))

theorem joint_peel_pay {y₁ y₂ y₃ y₄ y₅ y₆ H J K P R T X A B Y : Nat}
    (hH : 0<H) (hJ : 0<J) (hK : 0<K)
    (hy₁ : y₁*H≤A) (hy₂ : y₂*K≤B) (hy₃ : y₃*J≤P) (hy₄ : 6*y₄≤X)
    (hy₅ : 6*y₅≤R) (hy₆ : y₆≤K) (hp : P*T≤Y*H) (hr : R*T≤Y*J) :
    36*(y₁*(y₂*(y₃*(y₄*(y₅*y₆)))))*T^2 ≤ (A*B)*(Y^2*X) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hH (Nat.mul_pos hJ hK))
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hy₁ hy₂) hy₄)
    (Nat.mul_le_mul (Nat.mul_le_mul hy₆ (le_trans (Nat.mul_le_mul_right _ hy₃) hp))
      (le_trans (Nat.mul_le_mul_right _ hy₅) hr))
  exact le_trans (le_of_eq (by ring)) (le_trans h₀ (le_of_eq (by ring)))

theorem Prior.joint_peel_bound (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (he : JointFloor x 7 e) (ht : e.card≤6) :
    36*(∏ r∈e,jointCharges x r)*a (6*x)^2 ≤
      (a (5*x)*a (3*x))*(a (15*x-1)^2 * a x) := by
  obtain ⟨y₁,y₂,y₃,y₄,y₅,y₆,hy₁,hy₂,hy₃,hy₄,hy₅,hy₆,hh⟩ := h.joint_peel hn hx he ht
  obtain ⟨hp,hr⟩ := h.joint_peel_price hn hx
  rw [hh]
  have hb : 6≤a (x/8) := by rw [←show a 4=6 by decide];exact term_mono (by omega)
  have hc := positive (by omega : 0<x/9)
  have hv : 0<jointH x ∧ 0<jointJ x ∧ 0<jointK x := by unfold jointH jointJ jointK;omega
  rw [Nat.mul_comm y₄] at hy₄
  rw [Nat.mul_comm y₅] at hy₅
  exact joint_peel_pay (positive hv.1) (positive hv.2.1) (positive hv.2.2)
    hy₁ hy₂ hy₃ (le_trans (Nat.mul_le_mul_right _ hb) hy₄)
    (le_trans (Nat.mul_le_mul_right _ hb) hy₅)
    (le_trans (Nat.le_mul_of_pos_right _ hc) hy₆) hp hr

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_peel_price
#print axioms A211384Rounding.joint_peel_pay
#print axioms A211384Rounding.Prior.joint_peel_bound
