import A211384Track22FiniteJointLossOrbitQuads

/-!
# Ordering the seven prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 500000 in
theorem Prior.joint_hept_middle_eleven (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (ht : t∈z.primeFactors)
    (hi : r=11) (hj : s=13) (hk : t=29) :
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
    (by omega) (by omega : 2*5*r≤5*t)
  have h₅ := h.joint_hept_end hc hn hr (by decide : 0<5) (by decide)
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

structure JointHeptLine (z r s t u v w : Nat) : Prop where
  f₀ : 7∈z.primeFactors
  f₁ : r∈z.primeFactors
  f₂ : s∈z.primeFactors
  f₃ : t∈z.primeFactors
  f₄ : u∈z.primeFactors
  f₅ : v∈z.primeFactors
  f₆ : w∈z.primeFactors
  h₁ : 7<r
  h₂ : r<s
  h₃ : s<t
  h₄ : t<u
  h₅ : u<v
  h₆ : v<w

theorem JointHeptLine.lower (o : JointHeptLine z r s t u v w) :
    (r=11 ∨ 13≤r) ∧ 13≤s ∧ 17≤t ∧ (u=19 ∨ 23≤u) ∧
    (v=23 ∨ v=29 ∨ 31≤v) ∧ (w=29 ∨ w=31 ∨ 37≤w) ∧
    (v=23 → r=11 ∧ s=13) ∧ (u=19 → r=11 ∧ s=13) ∧ (w≤31 → 13≤r → r=13) := by
  have h₁ := o.h₁
  have h₂ := o.h₂
  have h₃ := o.h₃
  have h₄ := o.h₄
  have h₅ := o.h₅
  have h₆ := o.h₆
  have hr := joint_orbit_primes (joint_orbit_factor o.f₁).prime (by omega)
  have hs := joint_orbit_primes (joint_orbit_factor o.f₂).prime (by omega)
  have ht := joint_orbit_primes (joint_orbit_factor o.f₃).prime (by omega)
  have hu := joint_orbit_primes (joint_orbit_factor o.f₄).prime (by omega)
  have hv := joint_orbit_primes (joint_orbit_factor o.f₅).prime (by omega)
  have hw := joint_orbit_primes (joint_orbit_factor o.f₆).prime (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.JointHeptLine.lower
