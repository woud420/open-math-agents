import A211384Track22FiniteJointLossMildCapSixty

/-!
# Avoiding q equal to 73
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_cap_seventy (h : Prior n) (hz : 2869≤z) (hn : 30*z≤n)
    (dx : 13*x=z) (dt : 5*t=z) :
    a (73*x)*a (2*(7*(z-1)))≤a (2*(73*t))*a (3*(z-1)) := by
  have hr : z-1+1=z := by clear dx dt;omega
  have hm := h.span_cover (by decide : 0<2) (by decide : 0<5) (by decide)
    (by linarith only [hz,dx] : 2<73*x) (by linarith only [hz,hr] : 0<2*(7*(z-1)))
    (by linarith only [hz,dx,hr] : 73*x≤2*(3*(z-1))) (by linarith only [hz,hr])
    (by linarith only [hz,dx,dt] : 5*(73*x)+2*5≤2*(73*t))
    (by linarith only [hz,hr,dt]) (by linarith only [hz,hn,dt])
  exact le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))

theorem Peak.joint_cap_seventy (h : Peak 2 73 z) (hz : 27≤z)
    (hs : (test 2 73 z).oneSided (a (z-1)+2)) (hf : (test 2 73 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 73 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) : False := by
  obtain ⟨ht,hu,_,hx,hr⟩ := joint_bridge_orbit (h.joint_fold_support hz hs hf hh ho hc h₅)
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hz' : z-1+1=z := by omega
  have h₄ := h.before.joint_cap_seventy h₀ (by omega) hx.ind.symm ht.ind.symm
  have dr := hr.ind
  have dx := hx.ind
  have du := hu.ind
  have h₁ := h.joint_cap_cross hz hd hr (b:=3) (by decide) (le_refl _)
    (by linarith only [h₀,dr,hz'])
  have h₂ := h.joint_cap_cross hz hd hx (b:=5) (by decide)
    (by linarith only [h₀,dr,hz'] : 73*(z/19)≤5*(z-1))
    (by linarith only [h₀,dx,hz'])
  have h₃ := h.joint_cap_between hz hd hx (b:=7) (by decide)
    (by linarith only [h₀,dx,hz']) (le_refl (2*(7*(z-1)))) (by clear dr dx du;omega)
    (by linarith only [h₀,du,dx] : 73*(z/7)≤2*(73*(z/13)))
  exact joint_cap_square (h.joint_cap_power hz hs hf hh ho hc) h₁ h₂ h₃
    (Nat.mul_le_mul_right (jointOrbitTerm 73 z 7) h₄) (h.joint_orbit_point ht).2
    (h.joint_orbit_bridge ht hu (by decide)) (hu.term h)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cap_seventy
