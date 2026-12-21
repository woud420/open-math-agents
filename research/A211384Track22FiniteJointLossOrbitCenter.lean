import A211384Track22FiniteJointLossOrbitTeens

/-!
# Paying for the third deletion at seven from a large prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_middle (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (ht : t∈z.primeFactors)
    (hi : r=7) (hj : s=13) (hk : t=29 ∨ t=31) :
    jointHept z r*jointHept z s*jointHept z t≤a (z-1)^3 := by
  have h₁ := h.joint_orbit_join hc hn hr hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤3*r)
  rw [Nat.one_mul] at h₁
  have h₂ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c0 := (le_trans (Nat.mul_le_mul_left _ h₁) h₂)
  have h₃ := h.joint_orbit_join hc hn hs ht (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*t≤5*s)
  rw [Nat.one_mul] at h₃
  have h₄ := h.joint_orbit_join hc hn ht hr (by decide : 0<5) (by decide)
    (by omega) (by omega : 2*5*r≤3*t)
  have h₅ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c1 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₃) h₄)) h₅)
  have h₆ := h.joint_orbit_join hc hn ht hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤1*t)
  rw [Nat.one_mul] at h₆
  have h₇ := h.joint_orbit_join hc hn hs ht (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*t≤5*s)
  have h₈ := h.joint_orbit_join hc hn ht hs (by decide : 0<5) (by decide)
    (by omega) (by omega : 2*5*s≤5*t)
  have h₉ := h.joint_hept_end hc hn hs (by decide : 0<5) (by decide)
    (by omega)
  have c2 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₆) h₇)) h₈)) h₉)
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul c0 c1) c2) (le_of_eq (by ring)))

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_outer (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (ht : t∈z.primeFactors)
    (hi : r=7) (hk : 33≤t) :
    jointHept z r*jointHept z t≤a (z-1)^2 := by
  have h₁ := h.joint_orbit_join hc hn hr hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤3*r)
  rw [Nat.one_mul] at h₁
  have h₂ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c0 := (le_trans (Nat.mul_le_mul_left _ h₁) h₂)
  have h₃ := h.joint_orbit_join hc hn ht ht (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*t≤3*t)
  rw [Nat.one_mul] at h₃
  have h₄ := h.joint_orbit_join hc hn ht ht (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*t≤7*t)
  have h₅ := h.joint_orbit_join hc hn ht hr (by decide : 0<7) (by decide)
    (by omega) (by omega : 2*7*r≤3*t)
  have h₆ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c1 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₃) h₄)) h₅)) h₆)
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul c0 c1) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_middle
#print axioms A211384Rounding.Prior.joint_hept_outer
