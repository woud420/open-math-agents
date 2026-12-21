import A211384Track22FiniteJointLossOrbitFull5Low

/-!
# The final bound for any least prime in the seven prime case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_full_five (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card=7) (hy : a (z-1)^11<a (2*z)^3) :
    a (Nat.sqrt z)*Q 2 z^3<a (z-1)^5 := by
  have h₃ := (h.joint_full_large hz hs hf hh ho hc hy).1
  obtain ⟨p,r,s,t,u,v,w,o⟩ := joint_full_sort ho h₃ hc
  by_cases he : p=5
  · subst p
    have hq := h.pair.right.large
    have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
    by_cases hi : 17≤s
    · have hn' : ¬Nat.Prime z := by
        intro hp
        rw [Nat.Prime.primeFactors hp,Finset.card_singleton] at hc
        omega
      exact h.joint_hept_final hz hs hf hh hc (h.before.joint_full_five_high o hn' hn hi)
    obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
    have h₁ := Nat.pow_le_pow_left (h.before.joint_full_five_low o hn hm ha (by omega)) 3
    have h₂ := Nat.pow_lt_pow_left hy (by decide : (2:Nat)≠0)
    rw [←Nat.pow_mul,←Nat.pow_mul] at h₁ h₂
    exact False.elim (Nat.not_lt_of_ge (Nat.pow_le_pow_right
      (positive (by omega)) (by decide : 7*3≤11*2)) (lt_of_lt_of_le h₂ h₁))
  apply h.joint_hept_complete hz hs hf hh _ hc
  intro i hi
  rw [o.hset] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have hw := o.hw
  have := odd_prime_not_even (joint_orbit_factor o.fp).prime (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_full_five
