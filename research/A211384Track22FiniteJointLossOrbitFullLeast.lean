import A211384Track22FiniteJointLossOrbitFullAll

/-!
# An absolute least prime bound without a restriction on the opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_binary (h : Prior n) (o : JointFull z p r s t u v w)
    (hc : ¬Nat.Prime z) (hn : z≤n) (ha : a (2*z)=modulus (2*z))
    (hp : 255≤p) : 3*Q 2 z≤a (z-1) := by
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have hw := o.hw
  have h₀ := h.joint_hept_end hc hn o.fp (by decide : 0<127) (by decide) (by omega)
  have h₁ := h.joint_orbit_join hc hn o.fr o.fp (by decide : 0<63) (by decide)
    (by omega) (joint_orbit_carry hr)
  have h₂ := h.joint_orbit_join hc hn o.fs o.fr (by decide : 0<31) (by decide)
    (by omega) (joint_orbit_carry hs)
  have h₃ := h.joint_orbit_join hc hn o.ft o.fs (by decide : 0<15) (by decide)
    (by omega) (joint_orbit_carry ht)
  have h₄ := h.joint_orbit_join hc hn o.fu o.ft (by decide : 0<7) (by decide)
    (by omega) (joint_orbit_carry hu)
  have h₅ := h.joint_orbit_join hc hn o.fv o.fu (by decide : 0<3) (by decide)
    (by omega) (joint_orbit_carry hv)
  have h₆ := h.joint_orbit_join hc hn o.fw o.fv (by decide : 0<1) (by decide)
    (by omega) (joint_orbit_carry hw)
  have h₇ := (joint_place_composite hc o.fw).1
  have h₈ := le_trans (by decide : 3≤a 2) (term_mono (by omega : 2≤1*(z/w)))
  have h₉ := joint_hept_binary (lt_of_lt_of_le (by decide : 1<5)
    (le_trans o.hl (Nat.le_of_dvd o.pos (joint_orbit_factor o.fp).dvd))) ha
  rw [o.hset] at h₉
  repeat rw [Finset.prod_insert (by simp;omega)] at h₉
  rw [Finset.prod_singleton] at h₉
  rw [Nat.mul_comm]
  apply le_trans (Nat.mul_le_mul h₉ h₈)
  simp only [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₆) h₅))
      h₄)) h₃)) h₂)) h₁)) h₀

theorem Peak.joint_full_least (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card=7) :
    ∃ p∈z.primeFactors,p<255 := by
  by_cases h₃ : 3∣z
  · exact ⟨3,Nat.mem_primeFactors.mpr ⟨by decide,h₃,by omega⟩,by decide⟩
  obtain ⟨p,r,s,t,u,v,w,o⟩ := joint_full_sort ho h₃ hc
  refine ⟨p,o.fp,?_⟩
  have hn : ¬Nat.Prime z := by
    intro hp
    rw [Nat.Prime.primeFactors hp,Finset.card_singleton] at hc
    omega
  have := h.pair.right.large
  have hj := slot_gcd h
  obtain ⟨_,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  by_contra! hu
  have := h.before.joint_full_binary o hn (Nat.le_mul_of_pos_left _ (by omega)) ha hu
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_binary
#print axioms A211384Rounding.Peak.joint_full_least
