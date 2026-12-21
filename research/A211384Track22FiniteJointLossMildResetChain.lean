import A211384Track22FiniteJointLossMildResetBalance

/-!
# Charging four odd intervals to the first deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointResetPaid (q x : Nat) :=
  1296*(a (q*(7*(x/17)))*a (q*(7*(x/19)))*a (7*x))≤
    a (5*(7*x)-1)^2*(a (q*(x/11))*a (q*(x/13))*a (q*(x/17))*a (q*(x/19))*a x)

theorem Peak.joint_reset_chain (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (he : z.primeFactors={5,7,11,13,17,19}) (hu : q=41 ∨ q=43 ∨ q=47) :
    ∃ R S T,
    a (z-1)*R<6*jointOrbitTerm q z 5 ∧
    a (z-1)*S<6*R ∧
    a (z-1)*T<6*S ∧
    a (z-1)*jointOrbitTerm q z 35<6*T := by
  obtain ⟨hp,hr,hs',ht,_⟩ := joint_bridge_orbit he
  have hb : JointOrbitPoint z 55 :=
    ⟨(show Nat.Coprime 5 11 by decide).mul_dvd_of_dvd_of_dvd hp.1 hs'.1,by decide,by decide⟩
  have hc : JointOrbitPoint z 35 :=
    ⟨(show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd hp.1 hr.1,by decide,by decide⟩
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hz' : z-1+1=z := by omega
  have hh' : 2*(3*(z-1))<2*q*z := by rcases hu with rfl|rfl|rfl <;> omega
  have hd₁ := h.joint_cap_cross hz hd hp (b:=7) (by decide) (le_refl _)
    (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hz',hp.ind])
  have hd₂ := h.joint_cap_cross hz hd hr (b:=5) (by decide) (le_refl _)
    (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hz',hr.ind])
  have hd₃ := h.joint_cap_cross hz hd ht (b:=3) (by decide) (le_refl _)
    (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hz',ht.ind])
  have hd₄ := h.joint_cap_between hz hd hb (b:=1) (by decide)
    (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hz',hb.ind])
    (by simp : 2*(1*(z-1))≤2*(z-1)) (by omega)
    (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hb.ind,hc.ind] : q*(z/35)≤2*(q*(z/55)))
  refine ⟨jointOrbitTerm q z 7,jointOrbitTerm q z 13,a (2*(z-1)),?_,?_,?_,hd₄⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono
      (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hz',hr.ind] : q*(z/7)≤7*(z-1)))) hd₁
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono
      (by rcases hu with rfl|rfl|rfl <;> linarith only [h₀,hz',ht.ind] : q*(z/13)≤5*(z-1)))) hd₂
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(z-1)≤3*(z-1)))) hd₃

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_reset_chain
