import A211384Track22FiniteJointLossMildBumpRise

/-!
# No adjacent factors 13, 11, 7 under q equal to 19 when 25 divides z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_bump_nineteen (h : Prior n) (hz : 2869≤z) (hn : 6*z≤n)
    (dx : 11*x=z) (dt : 7*t=z) :
    a (19*x)*a (2*(z-1))≤a (2*(19*t))*a (z-1) := by
  have hr : z-1+1=z := by clear dx dt;omega
  have hm := h.span_cover (by decide : 0<2) (by decide : 0<3) (by decide)
    (by linarith only [hz,dx] : 2<19*x) (by linarith only [hz,hr] : 0<2*(z-1))
    (by linarith only [hz,dx,hr] : 19*x≤2*(z-1)) (by linarith only [hz,hr])
    (by linarith only [hz,dx,dt] : 3*(19*x)+2*3≤2*(19*t))
    (by linarith only [hz,hr,dt]) (by linarith only [hz,hn,dt])
  exact le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))

theorem Peak.joint_bump_nineteen (h : Peak 2 19 z) (hz : 27≤z)
    (hs : (test 2 19 z).oneSided (a (z-1)+2)) (hf : (test 2 19 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 19 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hp : 25∣z) : False := by
  obtain ⟨_,ht,hx,hy,_⟩ := joint_bridge_orbit (h.joint_fold_support hz hs hf hh ho hc h₅)
  have hr : JointOrbitPoint z 25 := ⟨hp,by decide,by decide⟩
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hz' : z-1+1=z := by omega
  have h₁ := h.joint_bump_rise hz hs hf hh ho hc h₅
  have h₂ := h.before.joint_bump_nineteen h₀ (by omega) hx.ind.symm ht.ind.symm
  have dr := hr.ind
  have dx := hx.ind
  have dy := hy.ind
  have h₃ := h.joint_cap_between hz hd hr (b:=1) (by decide)
    (by linarith only [h₀,hz',dr]) (by simp : 2*(1*(z-1))≤2*(z-1)) (by clear dr dx dy;omega)
    (by linarith only [h₀,dy,dr] : 19*(z/13)≤2*(19*(z/25)))
  have h₄ := le_trans h₂ (Nat.mul_le_mul_right _ (le_trans (h.joint_orbit_point ht).2
    (Nat.mul_le_mul_left _ (h.joint_orbit_bridge ht hy (by decide)))))
  have h₅' : a (19*(z/11))<6*(Q 2 z*Q 2 z) := by
    apply Nat.lt_of_mul_lt_mul_right _ (a:=a (z-1)*a (19*(z/13)))
    have h₆ := Nat.mul_lt_mul_of_pos_left h₃ (hx.term h)
    unfold jointOrbitTerm at h₆ h₄
    exact lt_of_le_of_lt (le_of_eq (by ac_rfl)) (lt_of_lt_of_le h₆
      (le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul_left 6 h₄) (le_of_eq (by ring)))))
  have h₆ := le_trans (term_mono (by linarith only [h₀,dx] : 3*z+8≤2*(19*(z/11))))
    (h.joint_orbit_point hx).2
  have h₇ := Nat.mul_le_mul_left (Q 2 z) h₅'.le
  have h₈ := Nat.mul_le_mul_right (Q 2 z^3) (by decide : 6≤64^3)
  exact Nat.not_lt_of_ge (le_trans h₆ (le_trans h₇ (le_trans (le_of_eq (by ring)) h₈))) h₁

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bump_nineteen
