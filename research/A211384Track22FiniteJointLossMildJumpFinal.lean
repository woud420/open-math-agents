import A211384Track22FiniteJointLossMildJumpForty

/-!
# The first deletion above 41 must have a nearby jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_jump_final (h : Prior n) (hz : 2869≤z) (hn : 14*z≤n)
    (dx : 25*x≤q*z) (dx' : q*z<25*x+25) (dt : 7*t=z) (hq : q=43 ∨ q=47) :
    a (x)*a (2*(3*(z-1)))≤a (2*(q*t))*a (z-1) := by
  have hr : z-1+1=z := by clear dx dx' dt;omega
  have hm := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by rcases hq with rfl|rfl <;> linarith only [hz,dx,dx'] : 2<x)
    (by linarith only [hz,hr] : 0<2*(3*(z-1)))
    (by rcases hq with rfl|rfl <;> linarith only [hz,dx,hr] : x≤2*(z-1))
    (by linarith only [hz,hr])
    (by rcases hq with rfl|rfl <;> linarith only [hz,dx,dt] : 7*(x)+2*7≤2*(q*t))
    (by rcases hq with rfl|rfl <;> linarith only [hz,hr,dt])
    (by rcases hq with rfl|rfl <;> linarith only [hz,hn,dt])
  exact le_trans hm (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))

set_option maxHeartbeats 400000 in
theorem Peak.joint_jump_final (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hp : 5*d≤q*(z/5)) (hp' : q*(z/5)<5*d+5)
    (hq : q=43 ∨ q=47) : 43690*a (5*d)<a (q*(z/5)) := by
  by_contra! hj
  have he := h.joint_fold_support hz hs hf hh ho hc h₅
  obtain ⟨hh₅,hu,_,hx,_⟩ := joint_bridge_orbit he

  have ht : JointOrbitPoint z 17 :=
    ⟨(joint_orbit_factor (show 17∈z.primeFactors by rw [he];decide)).dvd,by decide,by decide⟩
  have h₀ := (h.high_slot (by clear * - hz;omega) hs hf hh).1
  have hz' : z-1+1=z := by clear * - hz;omega
  have h₁ := h.joint_bump_rise hz hs hf hh ho hc h₅
  have hd₁ : 25*d≤q*z := by rcases hq with rfl|rfl <;> linarith only [hp,hh₅.ind]
  have hd₂ : q*z<25*d+25 := by rcases hq with rfl|rfl <;> linarith only [hp',hh₅.ind]
  have h₂ := h.before.joint_jump_final h₀ (Nat.mul_le_mul_right _ (by clear * - hq;omega))
    hd₁ hd₂ hu.ind.symm hq
  have dt := ht.ind
  have dx := hx.ind
  have h₃ := h.joint_cap_between hz hd ht (b:=3) (by decide)
    (by rcases hq with rfl|rfl <;> linarith only [h₀,dt,hz'])
    (le_refl _) (by clear * - hq hz;rcases hq with rfl|rfl <;>omega)
    (by rcases hq with rfl|rfl <;> linarith only [h₀,dt,dx] : q*(z/13)≤2*(q*(z/17)))
  have h₄ := h.joint_orbit_bridge hu hx (by decide)
  have h₅' := h.joint_orbit_point hu
  have h₆ := Nat.mul_le_mul_right (jointOrbitTerm q z 13) h₂
  have h₇ := le_trans (term_mono
    (by rcases hq with rfl|rfl <;> linarith only [h₀,hd₂] : 3*z+8≤2*d))
    (h.joint_jump_row h₀ hh₅ (by clear * - hq;omega) hh₅.ind.symm hp hp' hj)
  exact joint_jump_pay (hx.term h) h₁ h₇ h₆ h₃
    (le_trans h₅'.2 (Nat.mul_le_mul_left _ h₄))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_jump_final
