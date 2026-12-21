import A211384Track22FiniteJointLossOrbitFullSplit

/-!
# The isolated price at forty-seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_47 (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : p∈z.primeFactors) (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hv : v∈z.primeFactors) (hw : w∈z.primeFactors)
    (hi : p=5) (hj : r=7) (hk : s=17) (hl : v=29) (hu : w=47) :
    jointHept z p*jointHept z r*jointHept z s*jointHept z v*jointHept z w≤a (z-1)^5 := by
  have h₁ := h.joint_orbit_join hc hn hp hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤3*p)
  rw [Nat.one_mul] at h₁
  have h₂ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c0 := (le_trans (Nat.mul_le_mul_left _ h₁) h₂)
  have h₃ := h.joint_orbit_join hc hn hr hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤3*r)
  rw [Nat.one_mul] at h₃
  have h₄ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide)
    (by omega)
  have c1 := (le_trans (Nat.mul_le_mul_left _ h₃) h₄)
  have h₅ := h.joint_orbit_join hc hn hs hp (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*p≤1*s)
  rw [Nat.one_mul] at h₅
  have h₆ := h.joint_orbit_join hc hn hp hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤7*p)
  have h₇ := h.joint_hept_end hc hn hs (by decide : 0<7) (by decide)
    (by omega)
  have c2 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₅) h₆)) h₇)
  have h₈ := h.joint_orbit_join hc hn hv hv (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*v≤3*v)
  rw [Nat.one_mul] at h₈
  have h₉ := h.joint_orbit_join hc hn hv hv (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*v≤7*v)
  have h₁₀ := h.joint_orbit_join hc hn hv hw (by decide : 0<7) (by decide)
    (by omega) (by omega : 2*7*w≤23*v)
  have h₁₁ := h.joint_hept_end hc hn hw (by decide : 0<23) (by decide)
    (by omega)
  have c3 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₈) h₉)) h₁₀)) h₁₁)
  have h₁₂ := h.joint_orbit_join hc hn hw hw (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*w≤3*w)
  rw [Nat.one_mul] at h₁₂
  have h₁₃ := h.joint_orbit_join hc hn hw hp (by decide : 0<3) (by decide)
    (by omega) (by omega : 2*3*p≤1*w)
  have h₁₄ := h.joint_orbit_join hc hn hp hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤7*p)
  have h₁₅ := h.joint_hept_end hc hn hs (by decide : 0<7) (by decide)
    (by omega)
  have c4 := (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₁₂) h₁₃)) h₁₄)) h₁₅)
  unfold jointHept
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c0 c1) c2) c3) c4) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_47
