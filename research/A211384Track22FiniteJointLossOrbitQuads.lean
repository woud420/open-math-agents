import A211384Track22FiniteJointLossOrbitCenter

/-!
# Four prices at seven, eleven, twenty-nine and thirty-one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_square (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (ht : t∈z.primeFactors) (hu : u∈z.primeFactors)
    (hi : r=7) (hj : s=11) (hk : t=29) (hl : u=31) :
    jointHept z r*jointHept z s*jointHept z t*jointHept z u≤a (z-1)^4 := by
  have h₁ := h.joint_orbit_join hc hn hr hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤3*r)
  rw [Nat.one_mul] at h₁
  have h₂ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c0 := (le_trans (Nat.mul_le_mul_left _ h₁) h₂)
  have h₃ := h.joint_orbit_join hc hn hs hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤3*s)
  rw [Nat.one_mul] at h₃
  have h₄ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c1 := (le_trans (Nat.mul_le_mul_left _ h₃) h₄)
  have h₅ := h.joint_orbit_join hc hn ht hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤1*t)
  rw [Nat.one_mul] at h₅
  have h₆ := h.joint_orbit_join hc hn hs hu (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*u≤7*s)
  have h₇ := h.joint_orbit_join hc hn hu hs (by decide : 0<7) (by decide)
    (by omega) (by omega : 2*7*s≤5*u)
  have h₈ := h.joint_hept_end hc hn hs (by decide : 0<5) (by decide)
    (by omega)
  have c2 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₅) h₆)) h₇)) h₈)
  have h₉ := h.joint_orbit_join hc hn hu ht (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*t≤3*u)
  rw [Nat.one_mul] at h₉
  have h₁₀ := h.joint_orbit_join hc hn ht ht (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*t≤7*t)
  have h₁₁ := h.joint_orbit_join hc hn ht hu (by decide : 0<7) (by decide)
    (by omega) (by omega : 2*7*u≤15*t)
  have h₁₂ := h.joint_hept_end hc hn hu (by decide : 0<15) (by decide)
    (by omega)
  have c3 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₉) h₁₀)) h₁₁)) h₁₂)
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c0 c1) c2) c3) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_square
