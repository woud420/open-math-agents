import A211384Track22FiniteJointLossMild5Join

/-!
# Accounting for the four remaining denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild5_pay {A B C D E F H R S T U V Y : Nat}
    (hs : 3≤S) (ht : 3≤T) (hu : 3≤U) (hv : 3≤V)
    (ha : A≤B*C*D*E*F*H) (hb : H≤Y) (hc : B*R≤Y) (hd : C*S≤Y) (he : D*T≤Y)
    (hf : H*(E*U)*(F*V)≤Y^2*R ∨ D*T*(E*U)*(F*V)≤Y^2*R) :
    14*A≤Y^5 := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hs ht) (Nat.mul_le_mul hu hv)
  have h₂ : 14≤S*T*(U*V) := le_trans (by decide) h₁
  have h₃ : H*(D*T)*(E*U)*(F*V)≤Y*(Y^2*R) := by
    rcases hf with h|h
    · exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul he h)
    exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul hb h)
  apply le_trans (Nat.mul_le_mul h₂ ha)
  exact le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left B h₃) hd)
      (le_trans (le_of_eq (by ac_rfl)) (le_trans
        (Nat.mul_le_mul_right (Y*Y^2*Y) hc) (le_of_eq (by ring)))))

theorem joint_mild5_at (hp : IsPrime p)
    (hq : 0<q) (he : q∣5*p) (hi : i∈(p*x).primeFactors.erase p)
    (hl : 5< i) (hd : 2≤x/i) :
    3≤a (q*(x/i)) ∧ jointMildSource p q x i*a (q*(x/i))≤a (p*x-1) := by
  have hb := hp.large
  have h₀ := joint_mild_x hp hi
  have h₁ := Nat.mul_lt_mul_of_pos_right hl h₀.2.2
  rw [Nat.mul_div_cancel' h₀.2.1] at h₁
  rw [joint_mild_source he]
  refine ⟨le_trans (by decide : 3≤a 2) (term_mono (le_trans hd (Nat.le_mul_of_pos_left _ hq))),?_⟩
  rw [Nat.mul_comm 5,Nat.mul_assoc]
  exact term_mono (by have := Nat.mul_lt_mul_of_pos_left h₁ (by omega : 0<p);omega)

end A211384Rounding
#print axioms A211384Rounding.joint_mild5_pay
#print axioms A211384Rounding.joint_mild5_at
