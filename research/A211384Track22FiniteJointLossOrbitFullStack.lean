import A211384Track22FiniteJointLossOrbitFullShift

/-!
# Paying for five and seven from two other deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_stack (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : r=11 ∨ 17≤r) (hj : 31≤s) :
    jointHept z 5*jointHept z r*jointHept z s≤a (z-1)^3 := by
  have h₀ := h.joint_full_shift hc hn hp hs hj
  have h₁ := h.joint_full_shift_two hc hn hp hr hi
  rw [Nat.pow_succ']
  exact le_trans (le_of_eq (by simp only [jointHept];ring)) (Nat.mul_le_mul h₀ h₁)

theorem Prior.joint_full_side (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : 7∈z.primeFactors) :
    Q 2 (z/5)*a (z/5)*jointHept z 7≤a (z-1)^2 := by
  have h₁ := h.joint_orbit_join hc hn hp hr (by decide : 0<1) (by decide)
    (by decide) (by decide : 2*1*7≤3*5)
  have h₂ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide) (by decide)
  have h₃ := h.joint_orbit_join hc hn hr hr (by decide : 0<1) (by decide)
    (by decide) (by decide : 2*1*7≤3*7)
  simp only [Nat.one_mul] at h₁ h₃
  have h₄ := le_trans (Nat.mul_le_mul_left _ h₁) h₂
  have h₅ := le_trans (Nat.mul_le_mul_left _ h₃) h₂
  unfold jointHept
  rw [Nat.pow_two (a _)]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul h₄ h₅)

theorem Prior.joint_full_fours (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : 7∈z.primeFactors)
    (hs : s∈z.primeFactors) (ht : t∈z.primeFactors) (hi : 31≤s) (hj : 31≤t) :
    jointHept z 5*jointHept z 7*jointHept z s*jointHept z t≤a (z-1)^4 := by
  have h₁ := h.joint_full_side hc hn hp hr
  have h₂ := h.joint_full_shift hc hn hp hs hi
  have h₃ := h.joint_full_shift hc hn hp ht hj
  rw [show a (z-1)^4=a (z-1)^2*a (z-1)*a (z-1) by ring]
  exact le_trans (le_of_eq (by simp only [jointHept];ring))
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_stack
#print axioms A211384Rounding.Prior.joint_full_fours
