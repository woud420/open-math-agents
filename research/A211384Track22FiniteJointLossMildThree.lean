import A211384Track22FiniteJointLossMildTotal

/-!
# A binary drop at the second prime three requires seven prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild_three (h : Peak 2 3 z) (hz : 27≤z)
    (hs : (test 2 3 z).oneSided (a (z-1)+2)) (hf : (test 2 3 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 3 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6) : False := by
  have hc₀ := joint_tern_lower (h.span_double_six (by omega) ho hs hf hh) (by omega)
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hc
  have hi := o.hl
  by_cases he : 9<p
  · apply h.joint_mild_large hz hs hf hh hd (by omega) (by decide)
    intro i hi'
    rw [o.hset] at hi'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
    have hr := o.hr
    have hs := o.hs
    have ht := o.ht
    have hu := o.hu
    have hv := o.hv
    have hh' : 3^2=9 := by decide
    omega
  have hp := joint_orbit_primes (joint_orbit_factor o.fp).prime (by omega)
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  have hx' := Nat.pos_of_mul_pos_left (show 0<p*x by omega)
  subst z
  obtain ⟨hm,_,ha⟩ := h.step_resets (by omega) (by omega) hs hf
  have hb := h.before.joint_mild_total hx' (Nat.le_mul_of_pos_left _ (by decide))
    o (by omega) hm ha
  have h₁ := h.modulus_square_high hz hs hf hh
  rw [←hm] at h₁
  have h₂ := h.joint_mild_rise hz hs hf hh hd (by decide)
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (positive (by omega : 0<p*x))
  rw [Nat.mul_assoc,quot] at h₃
  apply Nat.not_lt_of_ge hb
  rw [show a (p*x-1)^4=a (p*x-1)^2*a (p*x-1)^2 by ring]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h₁.le) h₃

theorem Peak.joint_mild_three_descent (h : Peak 2 3 z) (hz : 27≤z)
    (hs : (test 2 3 z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 3 z+1))
    (hd : 6*Q 3 (z-1)≤Q 3 z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hn : ¬Nat.Prime z) : FailedComposite 2 3 z ∧ Earlier (2*3*z) :=
  h.test_descent (by omega) hn fun hf=>h.joint_mild_three hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_three
#print axioms A211384Rounding.Peak.joint_mild_three_descent
