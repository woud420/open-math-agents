import A211384Track22FiniteJointLossPlaceFamily

/-!
# Descent when two prime powers cover all but a prescribed factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_place_lines (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<c*b)
    (hw : c^2*2^(10*w*jointLength z)≤36*a (jointTwinRest (z/15))) :
    JointTwinLines (z/15) w := by
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hu : c≤a (jointTwinRest (z/15)) := by
    have hx : 100≤z/15 := by omega
    have hl : 36≤a (jointTwinRest (z/15)) := by
      apply le_trans (by decide : 36≤a 17)
      apply term_mono
      exact le_min (Nat.le_sqrt.mpr (by omega)) (by omega)
    have h₁ := Nat.le_mul_of_pos_right (c^2) (Nat.pow_pos (by decide : 0<2) (n:=10*w*jointLength z))
    apply (Nat.pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
    exact le_trans (le_trans h₁ hw) (by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ hl)
  have hv := le_trans hu (term_mono (le_trans (min_le_right _ _) (by omega : z/15/11≤z/29)))
  obtain ⟨x,hx,hb'⟩ := h.joint_place_full (by omega) hc hs hf hb ht
    (lt_of_lt_of_le hy (Nat.mul_le_mul_right _ hv))
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by omega) (by omega) hs hf).1
  rw [←hm] at h₂
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  rw [show z/15=x by omega] at hw ⊢
  subst z
  obtain ⟨ha,hr⟩ := joint_place_both (by omega) hb' hy
  have hw' : c^2*jointExclusion (15*x) w≤36*a (jointTwinRest x) := by
    rw [Nat.pow_mul] at hw
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tie_lcm_limit w) _)) hw
  obtain ⟨l,g,hl⟩ := h.before.joint_place_family hn (by omega) ho hm h₂ ha hr
    (Nat.pow_pos (Nat.lcmUpto_pos _)) hw'
  exact hl.lines (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_place_lines
