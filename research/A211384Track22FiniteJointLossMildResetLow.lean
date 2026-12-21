import A211384Track22FiniteJointLossMildResetBound

/-!
# The first projected row has no greedy jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_reset_low_aux (h : Peak 2 q (5*(7*x))) (hz : 27≤5*(7*x))
    (hs : (test 2 q (5*(7*x))).oneSided (a (5*(7*x)-1)+2)) (hf : (test 2 q (5*(7*x))).fits (a (5*(7*x)-1)+2))
    (hh : a (5*(7*x)-1)<2*(slots 2 q (5*(7*x))+1))
    (hd : Q 2 (5*(7*x))*a (5*(7*x)-1)<6*Q 2 (5*(7*x)-1))
    (he : (5*(7*x)).primeFactors={5,7,11,13,17,19}) (hu : q=41 ∨ q=43 ∨ q=47)
    (hn : ¬25∣5*(7*x)) :
    a (q*(7*x))≤2*a (q*(7*x)-1) := by
  by_contra! ha
  have hq := h.pair.right.large
  have h₁ : 100≤x := by
    obtain ⟨hr,hs',_,_⟩ := joint_reset_rows he
    have hd := (by decide : Nat.Coprime 11 13).mul_dvd_of_dvd_of_dvd hr hs'
    exact le_trans (by decide) (Nat.le_of_dvd (by clear * - hz;omega) hd)
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by clear * - hz;omega) (by clear * - hz;omega) hs hf).1
  rw [←hm] at h₂
  have h₃ : 35*x≤2*q*(5*(7*x)) := by
    rw [←Nat.mul_assoc 5 7]
    exact Nat.le_mul_of_pos_left _ (by clear * - hq;omega)
  have h₄ := h.before.joint_reset_bound h₃ h₁ he
    (by clear * - hu;omega : 41≤q) (by clear * - hu;omega) hm h₂
  have h₅ : 3≤q*(7*x) := le_trans (by clear * - h₁;omega : 3≤7*x)
    (Nat.le_mul_of_pos_left _ (by clear * - hq;omega))
  exact h.joint_reset_paid hz hs hf hh hd he hu (high_reset h₅ ha) hn h₄

theorem Peak.joint_reset_low (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) :
    a (q*(z/5))≤2*a (q*(z/5)-1) := by
  have he := h.joint_fold_support hz hs hf hh ho hc h₅
  have hu : q=41 ∨ q=43 ∨ q=47 := by
    have ht := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at ht
    omega
  have hn : ¬25∣z := by
    intro hp
    have hv := h.joint_bump_thirteen hz hs hf hh hd ho hc hp
    omega
  have hr := (joint_bridge_orbit he).2.1
  obtain ⟨x,hx⟩ := (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h₅ hr.1
  rw [Nat.mul_assoc] at hx
  subst z
  rw [Nat.mul_div_cancel_left _ (by decide : 0<5)]
  exact h.joint_reset_low_aux hz hs hf hh hd he hu hn

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_reset_low
