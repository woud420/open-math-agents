import A211384Track22JointThreeAll

/-!
# Transport at five when the final index is indivisible by three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.joint_five_transfer (h : Prior (2*(5*x))) (hd : 1<d)
    (ho : ¬3∣x) (hc : JointLow b (5*x)) (hr : Removed 5 x d)
    (hf : fits_five d x) : Q 5 d*Q 5 d≤b^3*Q 5 x := by
  obtain ⟨m,u,hm,hu,hl,hi,he⟩ := hf
  have := hr.lt (by omega)
  have h₁ := hc _ hd (Nat.dvd_trans hr.dvd (Nat.dvd_mul_left ..))
  have h₂ := hc _ (by omega : 1<5*x) (Nat.dvd_refl _)
  have hv := h.scale threePrime (by omega : 1<u) hm (.inl (by decide)) (by omega)
  have hh : 9*(m*u)<10*x := by
    apply Nat.lt_of_le_of_ne he
    intro hv
    have h₃ : 9∣10*x := ⟨_,hv.symm⟩
    omega
  have hw := h.scale threePrime (by omega : 1<m*u) (by decide : 0<3)
    (.inl (by decide)) (by omega)
  have hs := five_from_three hd hu hl h₁
  have ha := Nat.le_trans hs (Nat.mul_le_mul_left b hv)
  have hy := Nat.mul_le_mul ha (Nat.le_trans ha (Nat.mul_le_mul_left b hw))
  rw [Nat.mul_mul_mul_comm] at hy
  have hk := Nat.le_trans hy (Nat.mul_le_mul_left _ (tripled_twice (by omega) hi he h₂))
  rw [←Nat.mul_assoc (b*b),←Nat.pow_two b,←Nat.pow_succ] at hk
  exact hk

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_five_transfer
