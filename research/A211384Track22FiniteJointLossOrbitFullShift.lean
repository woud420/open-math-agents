import A211384Track22FiniteJointLossOrbitFullFive

/-!
# Paying for five from a larger deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_shift (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : r∈z.primeFactors) (hi : 31≤r) :
    Q 2 (z/5)*jointHept z r≤a (z-1) := by
  obtain ⟨k,hk,ho,ha,hb⟩ := A211384Rounding.joint_full_shift hr (.inr (by omega))
  have h₁ := h.joint_hept_self hc hn hr (by decide : 0<1) (by decide)
    (by decide : 2*1≤3) (by omega)
  have h₂ := h.joint_orbit_join hc hn hr hp (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*5≤1*r)
  have h₃ := h.joint_orbit_join hc hn hp hr (by decide : 0<1) (by decide)
    (by decide) (by rw [Nat.mul_comm k];omega : 2*1*r≤k*5)
  have h₄ := h.joint_hept_end hc hn hr hk ho hb
  simp only [Nat.one_mul] at h₁ h₂ h₃
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₁) h₂)) h₃)) h₄)

theorem Prior.joint_full_shift_two (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : r∈z.primeFactors) (hi : r=11 ∨ 17≤r) :
    Q 2 (z/5)^2*a (z/5)*jointHept z r≤a (z-1)^2 := by
  obtain ⟨k,hk,ho,ha,hb⟩ := A211384Rounding.joint_full_shift hr hi
  have h₁ := h.joint_orbit_join hc hn hp hr (by decide : 0<1) (by decide)
    (by decide) (by rw [Nat.mul_comm k];omega : 2*1*r≤k*5)
  have h₂ := h.joint_hept_end hc hn hr hk ho hb
  have h₃ := h.joint_orbit_join hc hn hr hp (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*5≤1*r)
  simp only [Nat.one_mul] at h₁ h₃
  have h₄ := le_trans (Nat.mul_le_mul_left _ h₁) h₂
  have h₅ := le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ h₃) h₁)) h₂
  unfold jointHept
  rw [Nat.pow_two (a _)]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul h₄ h₅)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_shift
#print axioms A211384Rounding.Prior.joint_full_shift_two
