import A211384Track22FiniteJointLossMildCapCrossPair

/-!
# Avoiding q equal to 67
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_cap_sixty (h : Prior n) (hz : 2869≤z) (hn : 20*z≤n)
    (dx : 13*x=z) (dy : 77*y=z) (dt : 7*t=z) :
    a (67*x)*a (67*x)≤a (2*(67*t))*a (2*(67*y)) := by
  have hm := h.span_cover (by decide : 0<3) (by decide : 0<3) (by decide)
    (by linarith only [hz,dx] : 3<67*x) (by linarith only [hz,dx] : 0<67*x)
    (by linarith only [hz,dx,dy] : 67*x≤3*(2*(67*y))) (by linarith only [hz,dx,dy])
    (by linarith only [hz,dx,dt] : 3*(67*x)+3*3≤2*(67*t))
    (by linarith only [hz,dx,dt]) (by linarith only [hz,hn,dt])
  exact le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))

theorem Peak.joint_cap_sixty (h : Peak 2 67 z) (hz : 27≤z)
    (hs : (test 2 67 z).oneSided (a (z-1)+2)) (hf : (test 2 67 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 67 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) : False := by
  obtain ⟨_,ht,hu,hx,hr⟩ := joint_bridge_orbit (h.joint_fold_support hz hs hf hh ho hc h₅)
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hy : JointOrbitPoint z 77 :=
    ⟨(show Nat.Coprime 7 11 by decide).mul_dvd_of_dvd_of_dvd ht.1 hu.1,by decide,by decide⟩
  have dr := hr.ind
  have dx := hx.ind
  have dy := hy.ind
  have hz' : z-1+1=z := by clear dr dx dy;omega
  have h₁ := h.joint_cap_between hz hd hy (b:=1) (by decide)
    (by linarith only [h₀,dy,hz'])
    (le_refl (2*(1*(z-1)))) (by clear dy dx dr;omega) (le_refl _)
  have h₂ := h.joint_cap_cross hz hd hr (b:=3) (by decide)
    (by clear dy dx dr;omega : 2*(1*(z-1))≤3*(z-1)) (by linarith only [h₀,dr,hz'])
  have h₃ := h.joint_cap_cross hz hd hx (b:=5) (by decide)
    (by linarith only [h₀,dr,hz'] : 67*(z/19)≤5*(z-1))
    (by linarith only [h₀,dx,hz'])
  have h₄ := h.before.joint_cap_sixty h₀ (by clear dr dx dy;omega) dx.symm dy.symm ht.ind.symm
  have h₅' : jointOrbitTerm 67 z 19*jointOrbitTerm 67 z 13*jointOrbitTerm 67 z 13≤
      a (2*(67*(z/7)))*a (2*(67*(z/77)))*a (67*(z/19)) := by
    unfold jointOrbitTerm
    rw [Nat.mul_assoc,Nat.mul_comm (a (67*(z/19)))]
    exact Nat.mul_le_mul_right _ h₄
  exact joint_cap_square (h.joint_cap_power hz hs hf hh ho hc) h₁ h₂ h₃
    h₅' (h.joint_orbit_point ht).2
    (h.joint_orbit_bridge ht hx (by decide)) (hx.term h)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_cap_sixty
