import A211384Track22FiniteJointLossMildBumpForty

/-!
# The remaining joint case above 41 with repeated divisor five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_bump_final (h : Prior n) (hz : 2869≤z) (hn : 14*z≤n)
    (dx : 25*x=z) (dt : 7*t=z) (hq : q=43 ∨ q=47) :
    a (q*x)*a (2*(3*(z-1)))≤a (2*(q*t))*a (z-1) := by
  have hr : z-1+1=z := by clear dx dt;omega
  have hm := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by rcases hq with rfl|rfl <;> linarith only [hz,dx] : 2<q*x)
    (by linarith only [hz,hr] : 0<2*(3*(z-1)))
    (by rcases hq with rfl|rfl <;> linarith only [hz,dx,hr] : q*x≤2*(z-1))
    (by linarith only [hz,hr])
    (by rcases hq with rfl|rfl <;> linarith only [hz,dx,dt] : 7*(q*x)+2*7≤2*(q*t))
    (by rcases hq with rfl|rfl <;> linarith only [hz,hr,dt])
    (by rcases hq with rfl|rfl <;> linarith only [hz,hn,dt])
  exact le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))

set_option maxHeartbeats 400000 in
theorem Peak.joint_bump_final (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hp : 25∣z)
    (hq : q=43 ∨ q=47) : False := by
  have he := h.joint_fold_support hz hs hf hh ho hc h₅
  obtain ⟨_,hu,_,hx,_⟩ := joint_bridge_orbit he
  have hr : JointOrbitPoint z 25 := ⟨hp,by decide,by decide⟩
  have ht : JointOrbitPoint z 17 :=
    ⟨(joint_orbit_factor (show 17∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hz' : z-1+1=z := by omega
  have h₁ := h.joint_bump_rise hz hs hf hh ho hc h₅
  have h₂ := h.before.joint_bump_final h₀ (Nat.mul_le_mul_right _ (by omega)) hr.ind.symm hu.ind.symm hq
  have dt := ht.ind
  have dx := hx.ind
  have h₃ := h.joint_cap_between hz hd ht (b:=3) (by decide)
    (by rcases hq with rfl|rfl <;> linarith only [h₀,dt,hz'])
    (le_refl _) (by clear dx dt;rcases hq with rfl|rfl <;>omega)
    (by rcases hq with rfl|rfl <;> linarith only [h₀,dt,dx] : q*(z/13)≤2*(q*(z/17)))
  have h₄ := h.joint_orbit_bridge hu hx (by decide)
  have h₅' := h.joint_orbit_point hu
  have h₆ := Nat.mul_le_mul_right (jointOrbitTerm q z 13) h₂
  exact joint_bump_pay (hx.term h) h₁ (h.joint_bump_start h₀ hr (by clear dx dt;omega)) h₆ h₃
    (le_trans h₅'.2 (Nat.mul_le_mul_left _ h₄))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bump_final
