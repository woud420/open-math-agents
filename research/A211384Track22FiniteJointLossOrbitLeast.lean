import A211384Track22FiniteJointLossOrbitJoin

/-!
# A uniform ceiling for the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_binary (h : Prior n) (o : JointOrbit z p r s t u v)
    (hc : ¬Nat.Prime z) (hn : z≤n) (ha : a (2*z)=modulus (2*z))
    (hp : 127≤p) : 3*Q 2 z≤a (z-1) := by
  have hp₀ := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  obtain ⟨hx,hx'⟩ := joint_place_composite hc o.fp
  obtain ⟨hy,_⟩ := joint_place_composite hc o.fv
  have hb := Nat.mul_le_mul_right (z/p) hp
  rw [hx'] at hb
  have h₀ := h.origin_join (by decide : 0<2) hx (by decide : 0<63) (.inr (by decide))
    (le_refl _) (by omega : 2*(63*(z/p))≤z-1) (by omega)
  have h₁ := h.joint_orbit_join hc hn o.fr o.fp (by decide : 0<31) (by decide)
    (by omega) (joint_orbit_carry hr)
  have h₂ := h.joint_orbit_join hc hn o.fs o.fr (by decide : 0<15) (by decide)
    (by omega) (joint_orbit_carry hs)
  have h₃ := h.joint_orbit_join hc hn o.ft o.fs (by decide : 0<7) (by decide)
    (by omega) (joint_orbit_carry ht)
  have h₄ := h.joint_orbit_join hc hn o.fu o.ft (by decide : 0<3) (by decide)
    (by omega) (joint_orbit_carry hu)
  have h₅ := h.joint_orbit_join hc hn o.fv o.fu (by decide : 0<1) (by decide)
    (by omega) (joint_orbit_carry hv)
  have h₆ := le_trans (by decide : 3≤a 2) (term_mono (by omega : 2≤1*(z/v)))
  rw [Nat.mul_comm]
  apply le_trans (Nat.mul_le_mul (o.binary ha) h₆)
  simp only [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ h₅) h₄)) h₃)) h₂)) h₁)) h₀

theorem Peak.joint_orbit_least (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (o : JointOrbit z p r s t u v) : p<127 := by
  have := h.pair.right.large
  have hj := slot_gcd h
  obtain ⟨_,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  by_contra! hu
  have := h.before.joint_orbit_binary o hc (Nat.le_mul_of_pos_left _ (by omega)) ha hu
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_binary
#print axioms A211384Rounding.Peak.joint_orbit_least
