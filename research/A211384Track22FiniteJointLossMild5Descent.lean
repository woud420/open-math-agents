import A211384Track22FiniteJointLossMild5All

/-!
# A binary drop at five also requires seven prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild5 (h : Peak 2 5 z) (hz : 27≤z)
    (hs : (test 2 5 z).oneSided (a (z-1)+2)) (hf : (test 2 5 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 5 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6) : False := by
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hc
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  have hx' := Nat.pos_of_mul_pos_left (show 0<p*x by omega)
  subst z
  obtain ⟨hm,_,ha⟩ := h.step_resets (by omega) (by omega) hs hf
  have hb := o.mild5_all h.before hx' (Nat.le_mul_of_pos_left _ (by decide)) hm ha
  exact Nat.not_lt_of_ge hb (h.joint_mild_five hz hs hf hh hd (by decide))

theorem Peak.joint_mild5_descent (h : Peak 2 5 z) (hz : 27≤z)
    (hs : (test 2 5 z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 5 z+1))
    (hd : 6*Q 5 (z-1)≤Q 5 z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hn : ¬Nat.Prime z) : FailedComposite 2 5 z ∧ Earlier (2*5*z) :=
  h.test_descent (by omega) hn fun hf=>h.joint_mild5 hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild5
#print axioms A211384Rounding.Peak.joint_mild5_descent
