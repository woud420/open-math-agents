import A211384Track22FiniteJointLossMild7Upper

/-!
# A binary drop at seven also requires seven prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild7 (h : Peak 2 7 z) (hz : 27≤z)
    (hs : (test 2 7 z).oneSided (a (z-1)+2)) (hf : (test 2 7 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 7 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6) :
    False := by
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hc
  have hi := o.hl
  have h₀ := joint_orbit_primes (joint_orbit_factor o.fp).prime hi
  by_cases h₅ : p=5
  · subst p
    obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
    have h₆ := h.joint_mild7_low hz hs hf hh hd hx
    have h₇ := h.modulus_square_high hz hs hf hh
    obtain ⟨hm,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
    rw [←hm] at h₇
    have h₈ := slot_gcd h
    have h₉ : a (z-1)≤2*Q 2 z := by omega
    subst z
    have hj := o.mild7_upper h.before (by omega) (Nat.le_mul_of_pos_left _ (by decide)) hm ha hb
    have hk : a (5*x-1)^3≤2*a (2*(5*x)) := by
      rw [←quot,Nat.pow_succ,Nat.mul_comm (a (5*x-1)^2),←Nat.mul_assoc]
      exact Nat.mul_le_mul h₉ h₇.le
    have hl := Nat.mul_lt_mul_of_pos_left h₆ (positive (by omega : 0<2*(5*x)))
    have hn := Nat.mul_lt_mul_of_pos_left hl (by decide : 0<4)
    apply Nat.not_lt_of_ge hj
    apply lt_of_le_of_lt _ (lt_of_lt_of_le hn _)
    · rw [show a (5*x-1)^6=a (5*x-1)^3*a (5*x-1)*a (5*x-1)^2 by ring]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul hk h₉))) (le_of_eq (by ring))
    exact le_trans (le_of_eq (show _=168*(a (2*(5*x))*a (7*(5*x))*a x) by ring))
      (Nat.mul_le_mul_right _ (by decide))
  have hc₀ := joint_tern_lower (h.span_double_six (by omega) ho hs hf hh) (by omega)
  apply h.joint_mild7_plain hz hs hf hh hd (by decide) (by omega)
  intro i hi'
  rw [o.hset] at hi'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  omega

theorem Peak.joint_mild7_descent (h : Peak 2 7 z) (hz : 27≤z)
    (hs : (test 2 7 z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 7 z+1))
    (hd : 6*Q 7 (z-1)≤Q 7 z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hn : ¬Nat.Prime z) : FailedComposite 2 7 z ∧ Earlier (2*7*z) :=
  h.test_descent (by omega) hn fun hf=>h.joint_mild7 hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild7
#print axioms A211384Rounding.Peak.joint_mild7_descent
