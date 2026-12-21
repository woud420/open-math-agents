import A211384Track22FiniteJointLossOrbitFive

/-!
# The binary quotient costs a cube of the square root term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_pay (h : Prior n) (o : JointOrbit z p r s t u v)
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z)) (hn : z≤n) :
    a (Nat.sqrt z)^3*a (2*z)^2≤a (z-1)^7 := by
  obtain ⟨x,hx,hd⟩ := o.decomp
  have h₁ := h.joint_orbit_five (joint_orbit_factor o.fp).prime
    (joint_orbit_factor o.fr).prime (joint_orbit_factor o.fs).prime
    (joint_orbit_factor o.ft).prime (joint_orbit_factor o.fu).prime (joint_orbit_factor o.fv).prime
    o.hl o.hr o.hs o.ht o.hu o.hv hx hd hn
  have h₂ := o.cost hx hd hm ha
  unfold SpanDoubleCost at h₂
  rw [Nat.mul_right_comm _ (a _) (Q p _)] at h₂
  have h₃ := Nat.pow_le_pow_left h₂ 2
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have h₄ : Nat.sqrt z ≤ (2*(r*(s*(t*(v*x))))) := by
    have ha₁ := Nat.le_mul_of_pos_left (v*x) (by omega : 0<t)
    have ha₂ := Nat.le_mul_of_pos_right v hx
    have ha₃ := Nat.le_mul_of_pos_left (t*(v*x)) (by omega : 0<s)
    have ha₄ := Nat.le_mul_of_pos_left (s*(t*(v*x))) (by omega : 0<r)
    have ha₅ : p*u≤r*(s*(t*(v*x))) := by
      exact Nat.mul_le_mul hr.le (by omega)
    have ha₆ : z≤(r*(s*(t*(v*x))))^2 := by
      rw [hd,Nat.pow_two]
      exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ ha₅)
    have ha₇ := Nat.sqrt_le_sqrt ha₆
    rw [Nat.pow_two,Nat.sqrt_eq] at ha₇
    omega
  have h₅ := Nat.mul_le_mul_left (2*r*s) (Nat.mul_le_mul_right (v*x) hu.le)
  have h₆ : (2*(r*(s*(t*(v*x)))))≤ (2*(r*(s*(u*(v*x))))) := by
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans h₅ (le_of_eq (by ac_rfl)))
  have h₇ := positive (by repeat' first | apply Nat.mul_pos | omega : 0<(2*(r*(s*(t*(u*x))))))
  apply le_trans (Nat.mul_le_mul _ h₃) h₁
  rw [show a (Nat.sqrt z)^3=a (Nat.sqrt z)*a (Nat.sqrt z)^2 by ring]
  exact le_trans (Nat.mul_le_mul (term_mono (le_trans h₄ h₆))
    (Nat.pow_le_pow_left (term_mono h₄) 2)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos h₇))

theorem Peak.joint_orbit_power (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) :
    a (Nat.sqrt z)^3*Q 2 z^2<a (z-1)^3 := by
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hl
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have h₁ := h.before.joint_orbit_pay o hm ha (Nat.le_mul_of_pos_left _ (by omega))
  have h₂ := (h.binary_above_square hz hs hf hh).2
  rw [←hm] at h₂
  rw [←quot 2 z,Nat.mul_pow,←Nat.mul_assoc] at h₁
  have h₃ := Nat.pow_lt_pow_left (lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.le_succ _) 2) h₂) (by decide : (2:Nat)≠0)
  have h₄ := positive (by omega : 0<z-1)
  have h₅ := positive (Nat.sqrt_pos.mpr (by omega : 1≤z))
  have h₆ := Nat.mul_pos (Nat.pow_pos (n:=3) h₅)
    (Nat.pow_pos (n:=2) (q_pos (by decide : 0<2) (by omega : 0<z)))
  apply Nat.lt_of_mul_lt_mul_right (a:=(a (z-1)^2)^2)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃ h₆)
    (le_trans h₁ (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_pay
#print axioms A211384Rounding.Peak.joint_orbit_power
