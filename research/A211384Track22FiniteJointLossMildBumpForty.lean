import A211384Track22FiniteJointLossMildBumpPay

/-!
# Two adjacent odd intervals above three for q equal to 41
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_bump_forty (h : Prior n) (hz : 2869≤z) (hn : 6*z≤n)
    (dx : 25*x=z) (dt : 17*t=z) :
    a (41*x)*a (41*t)≤a (5*(z-1))*a (z-1) := by
  have hr : z-1+1=z := by clear dx dt;omega
  have hm := h.span_cover (by decide : 0<2) (by decide : 0<3) (by decide)
    (by linarith only [hz,dx] : 2<41*x) (by linarith only [hz,dt] : 0<41*t)
    (by linarith only [hz,dx,hr] : 41*x≤2*(z-1)) (by linarith only [hz,hr,dt])
    (by linarith only [hz,dx,hr] : 3*(41*x)+2*3≤5*(z-1))
    (by linarith only [hz,hr,dt]) (by linarith only [hz,hn,hr])
  exact le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))

theorem Peak.joint_bump_forty (h : Peak 2 41 z) (hz : 27≤z)
    (hs : (test 2 41 z).oneSided (a (z-1)+2)) (hf : (test 2 41 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 41 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hp : 25∣z) : False := by
  have he := h.joint_fold_support hz hs hf hh ho hc h₅
  obtain ⟨_,hu,_,hx,_⟩ := joint_bridge_orbit he
  have hr : JointOrbitPoint z 25 := ⟨hp,by decide,by decide⟩
  have ht : JointOrbitPoint z 17 :=
    ⟨(joint_orbit_factor (show 17∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hz' : z-1+1=z := by omega
  have h₁ := h.joint_bump_rise hz hs hf hh ho hc h₅
  have h₂ := h.before.joint_bump_forty h₀ (by omega) hr.ind.symm ht.ind.symm
  have du := hu.ind
  have h₇ := ht.ind
  have h₃ := h.joint_cap_cross hz hd hu (b:=5) (by decide) (le_refl _)
    (by linarith only [h₀,du,hz'])
  have h₄ := h.joint_orbit_bridge hu hx (by decide)
  have h₅' := h.joint_orbit_bridge hx hr (by decide)
  have h₆ : jointOrbitTerm 41 z 17*jointOrbitTerm 41 z 7*jointOrbitTerm 41 z 25≤
      jointOrbitTerm 41 z 7*a (z-1)*a (5*(z-1)) := by
    unfold jointOrbitTerm
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left
      (a (41*(z/7))) h₂) (le_of_eq (by ac_rfl)))
  have h₈ := le_trans (term_mono (by linarith only [h₀,h₇] : 3*z+8≤2*(41*(z/17))))
    (h.joint_orbit_point ht).2
  exact joint_bump_pay (hr.term h) h₁ h₈ h₆ h₃ (le_trans h₄ (Nat.mul_le_mul_left _ h₅'))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bump_forty
