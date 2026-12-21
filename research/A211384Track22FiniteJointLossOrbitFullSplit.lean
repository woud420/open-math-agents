import A211384Track22FiniteJointLossOrbitFullStack

/-!
# A fourth shift using a partner below thirty-one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_shift_split (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : r=11 ∨ 17≤r) (hl : 31≤s) (hj : 2*s≤w*r) (hw : 0<w) (ho : ¬2∣w) (hu : 10*w≤s) :
    Q 2 (z/5)^2*jointHept z r*jointHept z s≤a (z-1)^2 := by
  obtain ⟨k,hk,hk',ha,hb⟩ := A211384Rounding.joint_full_shift hr hi
  have h₁ := h.joint_orbit_join hc hn hp hr (by decide : 0<1) (by decide)
    (by decide) (by rw [Nat.mul_comm k];omega : 2*1*r≤k*5)
  have h₂ := h.joint_hept_end hc hn hr hk hk' hb
  have h₃ := h.joint_orbit_join hc hn hr hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤w*r)
  have h₄ := h.joint_orbit_join hc hn hs hp hw ho (by omega) (by omega : 2*w*5≤1*s)
  have h₅ := h.joint_orbit_join hc hn hs hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤3*s)
  have h₆ := h.joint_orbit_join hc hn hs hp (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*5≤1*s)
  simp only [Nat.one_mul] at h₁ h₃ h₄ h₅ h₆
  have hh := le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ h₃) h₄)) h₁)) h₂
  have hh' := le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ h₅) h₆)) h₁)) h₂
  unfold jointHept
  rw [Nat.pow_two (a _)]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul hh hh')

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_shift_split
