import A211384Track22FiniteJointLossMild11Rise

/-!
# Binary drop for q = 11 requires seven prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild11 (h : Peak 2 11 z) (hz : 27≤z)
    (hs : (test 2 11 z).oneSided (a (z-1)+2)) (hf : (test 2 11 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 11 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6) :
    False := by
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hc
  have hi := o.hl
  have h₀ := joint_orbit_primes (joint_orbit_factor o.fp).prime hi
  have hr := o.hr
  have h₁ := o.hs
  have h₂ := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have h₃ := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
  by_cases hp : p<11
  · obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
    subst z
    have h₄ := (h.high_slot (by omega) hs hf hh).1
    have h₅ := Nat.mul_le_mul_right x hi
    have h₆ := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
    by_cases hr' : 11≤r
    · apply Nat.not_lt_of_ge (h.joint_mild11_keep hz hs hf hh o hp hr')
      exact h.joint_mild11_shift hz hs hf hh hd (by decide : 0<5) (by decide)
        (by decide) (by decide : 0<2) (by decide : 0<3) (by decide)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain rfl : p=5 := by omega
    obtain rfl : r=7 := by omega
    have h₇ := Nat.mul_div_cancel' (o.mild11_rungs h₆).1.1
    apply Nat.not_lt_of_ge (h.joint_mild11_pay hz hs hf hh o (by decide) (by decide) (by omega))
    exact h.joint_mild11_shift hz hs hf hh hd (by decide : 0<5) (by decide)
      (by decide) (by decide : 0<2) (by decide : 0<3) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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

theorem Peak.joint_mild11_descent (h : Peak 2 11 z) (hz : 27≤z)
    (hs : (test 2 11 z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 11 z+1))
    (hd : 6*Q 11 (z-1)≤Q 11 z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hn : ¬Nat.Prime z) : FailedComposite 2 11 z ∧ Earlier (2*11*z) :=
  h.test_descent (by omega) hn fun hf=>h.joint_mild11 hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild11
#print axioms A211384Rounding.Peak.joint_mild11_descent
