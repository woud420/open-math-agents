import A211384Track22FiniteJointLossTwinFamily

/-!
# Odd binary descent and the tenth distinct prime divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_twin_lines (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 2^(10*w*jointLength z)≤a (jointTwinRest (z/15))) :
    JointTwinLines (z/15) w := by
  obtain ⟨x,hx,hb'⟩ := h.joint_twin_pair hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by omega) (by omega) hs hf).1
  rw [←hm] at h₂
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  rw [show z/15=x by omega] at hw ⊢
  obtain ⟨u,hu,_,_,ha⟩ := h.joint_strip_row hz hs hf hh hc ho hb ht hy
  subst z
  rw [show u=x by omega] at ha
  have hr := joint_twin_price (by omega) hb' hy
  have hw' : jointExclusion (15*x) w≤a (jointTwinRest x) := by
    rw [Nat.pow_mul] at hw
    exact le_trans (Nat.pow_le_pow_left (tie_lcm_limit w) _) hw
  obtain ⟨l,g,hl⟩ := h.before.joint_twin_family hn (by omega) ho hm h₂ ha hr
    (Nat.pow_pos (Nat.lcmUpto_pos _)) hw'
  exact hl.lines (by omega)

theorem Peak.joint_twin_lines_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hw : 2^(10*w*jointLength z)≤a (jointTwinRest (z/15))) (he : ¬JointTwinLines (z/15) w) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he (h.joint_twin_lines hz hs hf hh hc ho hb ht hy hw))

theorem joint_twin_card (hx : 0<x) (hc : (15*x).primeFactors.card≤9) :
    (rungBand (5*x) 5).card≤7 := by
  have hi : 3∈(15*x).primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,by omega,by omega⟩
  have hj : 5∈((15*x).primeFactors.erase 3) :=
    Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,by omega,by omega⟩⟩
  have hu : rungBand (5*x) 5 ⊆ ((15*x).primeFactors.erase 3).erase 5 := by
    intro r hr
    obtain ⟨hr,h₁⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,
      Nat.primeFactors_mono (show 5*x∣15*x from ⟨3,by omega⟩) (by omega) hr⟩⟩
  have hv := Finset.card_le_card hu
  rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi] at hv
  omega


theorem Peak.joint_ten (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b) :
    10≤z.primeFactors.card ∧ RungPanel (5*(z/15)) 5 213 7 := by
  obtain ⟨x,hx,hx',_,_⟩ := h.joint_strip_row hz hs hf hh hc ho hb ht hy
  have hv : 0<jointTwinRest x :=
    lt_min (Nat.sqrt_pos.mpr (by omega)) (by omega)
  have hu : 2^(10*0*jointLength z)≤a (jointTwinRest (z/15)) := by
    rw [show z/15=x by omega,Nat.mul_zero,Nat.zero_mul,Nat.pow_zero]
    exact positive hv
  obtain ⟨l,g,⟨hl,he,hf',_⟩,_⟩ := h.joint_twin_lines hz hs hf hh hc ho hb ht hy hu
  rw [show z/15=x by omega] at hl hf' ⊢
  refine ⟨?_,l,hl,he⟩
  subst z
  by_contra! hv'
  exact Nat.not_lt_of_ge (le_trans (Finset.card_le_card hf')
    (joint_twin_card (by omega) (by omega))) he

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_twin_lines
#print axioms A211384Rounding.Peak.joint_twin_lines_descent
#print axioms A211384Rounding.joint_twin_card
#print axioms A211384Rounding.Peak.joint_ten
