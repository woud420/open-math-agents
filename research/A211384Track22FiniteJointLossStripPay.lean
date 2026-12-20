import A211384Track22FiniteJointLossPeelNine

/-!
# Allowance for an arbitrary deleted factor up to the sequence value at a ninth of the row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

theorem joint_strip_pay {y₁ y₂ y₃ y₄ y₅ y₆ H J K P R T X A B Y : Nat}
    (hH : 0<H) (hJ : 0<J) (hK : 0<K)
    (hy₁ : y₁*H≤A) (hy₂ : y₂*K≤B) (hy₃ : y₃*J≤P) (hy₄ : 6*y₄≤X)
    (hy₅ : 6*y₅≤R) (hy₆ : d*y₆≤K) (hp : P*T≤Y*H) (hr : R*T≤Y*J) :
    36*(d*(y₁*(y₂*(y₃*(y₄*(y₅*y₆))))))*T^2 ≤ (A*B)*(Y^2*X) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hH (Nat.mul_pos hJ hK))
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hy₁ hy₂) hy₄)
    (Nat.mul_le_mul (Nat.mul_le_mul hy₆ (le_trans (Nat.mul_le_mul_right _ hy₃) hp))
      (le_trans (Nat.mul_le_mul_right _ hy₅) hr))
  exact le_trans (le_of_eq (by ring)) (le_trans h₀ (le_of_eq (by ring)))

theorem Prior.joint_strip_bound (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (he : JointFloor x 7 e) (ht : e.card≤6) (hd : d≤a (x/9)) :
    36*(d*(∏ r∈e,jointCharges x r))*a (6*x)^2 ≤
      (a (5*x)*a (3*x))*(a (15*x-1)^2 * a x) := by
  obtain ⟨y₁,y₂,y₃,y₄,y₅,y₆,hy₁,hy₂,hy₃,hy₄,hy₅,hy₆,hh⟩ := h.joint_peel hn hx he ht
  obtain ⟨hp,hr⟩ := h.joint_peel_price hn hx
  rw [hh]
  have hb : 6≤a (x/8) := by rw [←show a 4=6 by decide];exact term_mono (by omega)
  rw [Nat.mul_comm y₆] at hy₆
  have hv : 0<jointH x ∧ 0<jointJ x ∧ 0<jointK x := by unfold jointH jointJ jointK;omega
  rw [Nat.mul_comm y₄] at hy₄
  rw [Nat.mul_comm y₅] at hy₅
  exact joint_strip_pay (positive hv.1) (positive hv.2.1) (positive hv.2.2)
    hy₁ hy₂ hy₃ (le_trans (Nat.mul_le_mul_right _ hb) hy₄)
    (le_trans (Nat.mul_le_mul_right _ hb) hy₅)
    (le_trans (Nat.mul_le_mul_right _ hd) hy₆) hp hr

end A211384Rounding
#print axioms A211384Rounding.joint_strip_pay
#print axioms A211384Rounding.Prior.joint_strip_bound
