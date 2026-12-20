import A211384Track22FiniteJointLossStripSeven

/-!
# A binary two-prime divisor forces a seven-prime remainder at the base row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointSeven (x : Nat) :=
  ∀ d, 0<d → d≤a (x/9) → 7≤(residual (C 3 5 x) d).primeFactors.card

theorem Peak.joint_strip_row (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b) :
    ∃ x,z=15*x ∧ 100≤x ∧ JointSeven x ∧ a (5*x)*a (3*x)<6*a (6*x) := by
  obtain ⟨x,hx,hb'⟩ := h.joint_peel_binary hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by omega) (by omega) hs hf).1
  rw [←hm] at h₂
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  subst z
  have hr := lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hb')
  refine ⟨x,rfl,by omega,fun _ hd hu=>h.before.joint_strip_seven hn
    (by omega) ho hm h₂ hr hd hu,?_⟩
  have hv := lt_of_le_of_lt (term_mono (by omega : 2*(5*x)≤15*x-1)) hr
  have hw := Nat.mul_lt_mul_of_pos_right hv
    (Nat.mul_pos (positive (by omega : 0<5*x)) (positive (by omega : 0<3*x)))
  rw [Nat.mul_assoc 6,Nat.mul_mul_mul_comm (Q 2 (5*x)),quot,quot,
    show 2*(3*x)=6*x by omega, Nat.mul_left_comm 6] at hw
  exact Nat.lt_of_mul_lt_mul_left hw

theorem Peak.joint_strip_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hv : (residual (C 3 5 (z/15)) d).primeFactors.card≤6)
    (hd : 0<d) (hu : d≤a (z/135)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨x,hx,_,he,_⟩ := h.joint_strip_row hz hs hf hh hc ho hb ht hy
  rw [show z/15=x by omega] at hv
  rw [show z/135=x/9 by omega] at hu
  exact Nat.not_lt_of_ge hv (he d hd hu)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_strip_row
#print axioms A211384Rounding.Peak.joint_strip_descent
