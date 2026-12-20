import A211384Track22FiniteJointLossPlaceLines

/-!
# A two-prime test after removing a growing cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_place_from (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (ht : a (z-1)<a (z/29)*b → ∃ x,z=15*x ∧
      b∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a z)) (hy : a (z-1)<c*b)
    (hw : c^2*2^(10*w*jointLength z)≤36*a (jointTwinRest (z/15))) :
    15∣z ∧ 10≤z.primeFactors.card ∧ RungPanel (5*(z/15)) 5 213 7 ∧ JointTwinLines (z/15) w := by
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
  obtain ⟨x,hx,hb'⟩ := ht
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
  have ⟨hu,hv,hf',_⟩ := hl
  refine ⟨⟨x,rfl⟩,?_,⟨l,hu,hv⟩,?_⟩
  · by_contra! hh
    exact Nat.not_lt_of_ge (le_trans (Finset.card_le_card hf')
      (joint_twin_card (by omega) (by omega))) hv
  exact hl.lines (by omega)

theorem Peak.joint_place_shape (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<c*b)
    (hw : c^2*2^(10*w*jointLength z)≤36*a (jointTwinRest (z/15))) :
    15∣z ∧ 10≤z.primeFactors.card ∧ RungPanel (5*(z/15)) 5 213 7 ∧ JointTwinLines (z/15) w := by
  exact h.joint_place_from hz hs hf hh hc ho
    (h.joint_place_full (by have := (h.high_slot (by omega) hs hf hh).1;omega) hc hs hf hb ht) hy hw

theorem Peak.joint_place_size (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    {e : Finset Nat} (he : e⊆z.primeFactors.erase 2) (ht : e.card≤2)
    (hb : b∣e.lcm (spanRisePart 2 z)) (hy : a (z-1)<c*b)
    (hw : c^2*2^(10*w*jointLength z)≤36*a (jointTwinRest (z/15))) :
    15∣z ∧ 10≤z.primeFactors.card ∧ RungPanel (5*(z/15)) 5 213 7 ∧ JointTwinLines (z/15) w := by
  exact h.joint_place_from hz hs hf hh hc ho
    (h.joint_place_cover (by have := (h.high_slot (by omega) hs hf hh).1;omega) hc he ht hb) hy hw

theorem Peak.joint_place_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (ht : (residual (requirement 2 q z) d).primeFactors.card≤2) (hd : 0<d)
    (hw : d^2*2^(10*w*jointLength z)≤9*a (jointTwinRest (z/15)))
    (hv : ¬15∣z ∨ z.primeFactors.card≤9 ∨ ¬RungPanel (5*(z/15)) 5 213 7 ∨
      ¬JointTwinLines (z/15) w) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  have hy := lt_of_lt_of_le hh (Nat.mul_le_mul_left _
    (corner_slot_limit h.pair.left.large h.pair.right.large (by omega : 0<z)))
  have hg : requirement 2 q z∣Q 2 z := by
    rw [need_eq (by decide) (Nat.zero_lt_of_lt h.pair.right.large) (by omega)]
    exact residual_dvd ..
  have hb := Nat.dvd_trans (residual_dvd (requirement 2 q z) d) hg
  have hy' : a (z-1)<(2*d)*residual (requirement 2 q z) d := by
    apply lt_of_lt_of_le hy
    rw [Nat.mul_assoc,Nat.mul_comm d]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.gcd_le_right (requirement 2 q z) hd))
    rw [residual_mul]
  have he : (2*d)^2*2^(10*w*jointLength z)≤36*a (jointTwinRest (z/15)) := by
    rw [Nat.mul_pow,Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ hw) (by rw [←Nat.mul_assoc])
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.joint_place_shape hz hs hf hh hc ho hb ht hy' he
  rcases hv with hv|hv|hv|hv
  · exact hv h₁
  · omega
  · exact hv h₃
  exact hv h₄

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_place_shape
#print axioms A211384Rounding.Peak.joint_place_size
#print axioms A211384Rounding.Peak.joint_place_descent
