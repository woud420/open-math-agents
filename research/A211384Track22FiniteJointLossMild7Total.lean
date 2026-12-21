import A211384Track22FiniteJointLossMild7Exact

/-!
# All six-prime rows starting at five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 1400000 in
theorem Prior.joint_mild7_total (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (o : JointOrbit (5*x) 5 r s t u v)
    (hr : JointMild7Index x r) (hs : JointMild7Index x s) (ht : JointMild7Index x t)
    (hu : JointMild7Index x u) (hv : JointMild7Index x v) :
    17^5*(jointMild7Weight x r*jointMild7Weight x s*jointMild7Weight x t*
      jointMild7Weight x u*jointMild7Weight x v*a x)≤a (5*x-1)^6 := by
  have h₀ := o.hr
  have h₁ := o.hs
  have h₂ := o.ht
  have h₃ := o.hu
  have h₄ := o.hv
  have pr := (joint_orbit_factor o.fr).prime
  have ps := (joint_orbit_factor o.fs).prime
  have pt := (joint_orbit_factor o.ft).prime
  have pu := (joint_orbit_factor o.fu).prime
  have pv := (joint_orbit_factor o.fv).prime
  have hp := joint_orbit_primes pr (by omega)
  have hq := joint_orbit_primes ps (by omega)
  have hk := joint_orbit_primes pt (by omega)
  have he : 17≤u ∧ 19≤v ∧ (11≤r → 23≤v) := by
    rcases o.mild5_line with h|h|h|h|h|h <;> omega
  have h₅ := h.joint_mild7_single hx hn hu he.1
  have h₆ := h.joint_mild7_single hx hn hv (by omega)
  have hb := term_mono (by omega : x≤5*x-1)
  by_cases hi : r=7
  · subst r
    have h₇ := h.joint_mild7_swap hx hn hr hu he.1 pu (.inl rfl)
    by_cases hj : 17≤t
    · have h₈ := h.joint_mild7_single hx hn ht hj
      by_cases hl : 17≤s
      · have h₉ := h.joint_mild7_single hx hn hs hl
        have hg := Nat.mul_le_mul h₇ (Nat.mul_le_mul (Nat.mul_le_mul h₈ h₉)
          (Nat.mul_le_mul h₆ hb))
        exact le_trans (le_of_eq (by ring)) (le_trans hg (le_of_eq (by ring)))
      have h₉ := h.joint_mild7_center hx hn hs (by omega) (by omega)
      have hg := Nat.mul_le_mul (Nat.mul_le_mul h₇ h₈) (Nat.mul_le_mul h₉ h₆)
      exact le_trans (le_of_eq (by ring)) (le_trans hg (le_of_eq (by ring)))
    obtain rfl : s=11 := by omega
    obtain rfl : t=13 := by omega
    by_cases hh : 23≤v
    · have h₈ := h.joint_mild7_swap hx hn ht hv (by omega) pv (.inr ⟨rfl,hh⟩)
      have h₉ := h.joint_mild7_center hx hn hs (by decide) (by decide)
      have hg := Nat.mul_le_mul h₇ (Nat.mul_le_mul h₈ h₉)
      exact le_trans (le_of_eq (by ring)) (le_trans hg (le_of_eq (by ring)))
    have ha := joint_orbit_primes pu (by omega)
    have hc := joint_orbit_primes pv (by omega)
    obtain rfl : u=17 := by omega
    obtain rfl : v=19 := by omega
    exact h.joint_mild7_exact hx hn hr hs ht hu hv
  have h₇ := h.joint_mild7_single hx hn ht (by omega)
  by_cases hj : 17≤s
  · have h₈ := h.joint_mild7_single hx hn hs hj
    by_cases hl : 17≤r
    · have h₉ := h.joint_mild7_single hx hn hr hl
      have hg := Nat.mul_le_mul (Nat.mul_le_mul h₅ h₆)
        (Nat.mul_le_mul (Nat.mul_le_mul h₇ h₈) (Nat.mul_le_mul h₉ hb))
      exact le_trans (le_of_eq (by ring)) (le_trans hg (le_of_eq (by ring)))
    have h₉ := h.joint_mild7_center hx hn hr (by omega) (by omega)
    have hg := Nat.mul_le_mul (Nat.mul_le_mul h₅ h₆)
      (Nat.mul_le_mul h₇ (Nat.mul_le_mul h₈ h₉))
    exact le_trans (le_of_eq (by ring)) (le_trans hg (le_of_eq (by ring)))
  have h₈ := h.joint_mild7_swap hx hn hs hv (by omega) pv (.inr ⟨by omega,by omega⟩)
  have h₉ := h.joint_mild7_center hx hn hr (by omega) (by omega)
  have hg := Nat.mul_le_mul (Nat.mul_le_mul h₅ h₇) (Nat.mul_le_mul h₈ h₉)
  exact le_trans (le_of_eq (by ring)) (le_trans hg (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild7_total
