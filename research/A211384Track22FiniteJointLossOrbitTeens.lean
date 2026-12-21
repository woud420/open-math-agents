import A211384Track22FiniteJointLossOrbitUpper

/-!
# Combining two binary deletions at thirteen and above
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_twelve (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : r=13) (hj : s=17) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  have h₁ := h.joint_orbit_join hc hn hr hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤3*r)
  rw [Nat.one_mul] at h₁
  have h₂ := h.joint_orbit_join hc hn hs hr (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*r≤5*s)
  have h₃ := h.joint_hept_end hc hn hr (by decide : 0<5) (by decide)
    (by omega)
  have c0 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₁) h₂)) h₃)
  have h₄ := h.joint_orbit_join hc hn hs hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤3*s)
  rw [Nat.one_mul] at h₄
  have h₅ := h.joint_orbit_join hc hn hs hr (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*r≤5*s)
  have h₆ := h.joint_hept_end hc hn hr (by decide : 0<5) (by decide)
    (by omega)
  have c1 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₄) h₅)) h₆)
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul c0 c1) (le_of_eq (by ring)))

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_thirteen (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : r=13) (hj : s=19 ∨ s=23) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  subst r
  have h₁ := h.joint_orbit_join hc hn hr hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*13≤3*13)
  rw [Nat.one_mul] at h₁
  have h₂ := h.joint_orbit_join hc hn hr hs (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*s≤(s/2)*13)
  have h₃ := h.joint_hept_end hc hn hs (by omega : 0<s/2) (by omega)
    (by omega)
  have c0 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₁) h₂)) h₃)
  have h₄ := h.joint_orbit_join hc hn hs hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*13≤3*s)
  rw [Nat.one_mul] at h₄
  have h₅ := h.joint_orbit_join hc hn hr hs (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*s≤(s/2)*13)
  have h₆ := h.joint_hept_end hc hn hs (by omega : 0<s/2) (by omega)
    (by omega)
  have c1 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₄) h₅)) h₆)
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul c0 c1) (le_of_eq (by ring)))

theorem Prior.joint_hept_two_more (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : 13≤r) (hj : 17≤s) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  by_cases hl : 15≤r
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul (h.joint_hept_single hc hn hr hl)
      (h.joint_hept_single hc hn hs (by omega))
  have ho := odd_prime_not_even (joint_orbit_factor hr).prime (by omega)
  have hp := joint_orbit_primes (joint_orbit_factor hs).prime (by omega)
  by_cases hw : 29≤s
  · exact h.joint_hept_next hc hn hr hs hi hw
  by_cases hw' : s=17
  · exact h.joint_hept_twelve hc hn hr hs (by omega) hw'
  exact h.joint_hept_thirteen hc hn hr hs (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_two_more
