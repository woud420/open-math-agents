import A211384BridgeFreshBound

/-!
# A quadratic obstruction with common factors allowed

Write E=ce with c=gcd(E,Y) and g=gcd(e,H+1). Since e divides V,
the second common divisor g divides c. The congruences reduce to a
quadratic in 2m−Jt where J=Dg. Its value is positive for 2m≤Jt.
-/

namespace A211384Bridge.SharedHalf
open A211384ABC
set_option maxHeartbeats 2200000

variable {X Y H E K D e c g J t m : ℕ}

theorem quotients (hh : 1<H) (hk : 1<K) (hd : 0<D)
    (hx : X+K=K*(c*e)+1)
    (he : e∣X*H+1) (hv : H+1∣D*(X*H+1)) (hg : g=e.gcd (H+1)) :
    ∃ t m : ℕ, 0<t ∧ 0 < m ∧ e*t+(H+1)=H*K ∧ (D*g)*(c*K+t)=(H+1)*m := by
  have h₀ : H+1<H*K := by nlinarith [Nat.mul_le_mul_left H (show 2≤K by omega)]
  have h₁ : e*(c*H*K)=X*H+1+(H*K-(H+1)) := by
    have h₁ : H*K-(H+1)+(H+1)=H*K := Nat.sub_add_cancel h₀.le
    symm;linear_combination H*hx+h₁
  obtain ⟨t,ht⟩ := (Nat.dvd_add_right he).mp (show e∣X*H+1+(H*K-(H+1)) by
    rw [←h₁];exact dvd_mul_right ..)
  have ht₀ : 0<t := Nat.pos_of_mul_pos_left
    (show 0<e*t by rw [←ht];exact Nat.sub_pos_of_lt h₀)
  have ht' : e*t+(H+1)=H*K := by rw [←ht,Nat.sub_add_cancel h₀.le]
  have h₂ : H+1∣e*(D*(c*K+t)) := by
    have h₃ : e*(D*(c*K+t))+D*(X*H+1)=(H+1)*(e*D*c*K) := by
      rw [ht] at h₁
      symm;linear_combination D*h₁
    exact (Nat.dvd_add_left hv).mp (by rw [h₃];exact dvd_mul_right ..)
  have h₃ : H+1∣(D*g)*(c*K+t) := by
    rw [hg,show D*e.gcd (H+1)*(c*K+t)=e.gcd (H+1)*(D*(c*K+t)) by ring]
    simpa [Nat.gcd_mul_right,Nat.gcd_comm] using Nat.dvd_gcd h₂ (dvd_mul_right (H+1) (D*(c*K+t)))
  obtain ⟨m,hm⟩ := h₃
  have hG : 0<g := by rw [hg];exact Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)
  exact ⟨t,m,ht₀,Nat.pos_of_mul_pos_left (show 0<(H+1)*m by rw [←hm];positivity),ht',hm⟩

theorem quadratic (hh : 1<H) (hj : 0<J) (ht : 0<t) (hc : 0<c)
    (hx : X+K=K*(c*e)+1) (ht' : e*t+(H+1)=H*K)
    (hm : J*(c*K+t)=(H+1)*m) (hu : H-1 ∣ J*X) :
    H-1 ≤ (16*J*max c t)^2 ∨ J*t<2*m := by
  by_cases h : J*t<2*m
  · exact .inr h
  left
  let u := J*t-2*m
  have h₀ : u+2*m=J*t := Nat.sub_add_cancel (by omega)
  have h₁ : H-1 ∣ u^2+J*(2*c+t)*u+J^2*c*t := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    let f := fun x : ℕ => (x:ZMod (H-1))
    have h₂ := congrArg f hx
    have h₃ := congrArg f ht'
    have h₄ := congrArg f hm
    have h₅ := (ZMod.natCast_eq_zero_iff ..).mpr hu
    have h₆ := congrArg f h₀
    have h₇ : (H:ZMod (H-1))=1 := by
      have h := congrArg f (show H=H-1+1 by omega)
      unfold f at h
      rw [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add] at h
      exact h
    unfold f at h₂ h₃ h₄ h₆
    push_cast at *
    rw [h₇] at h₃ h₄
    linear_combination -↑J^2*↑c*↑t*h₂ - ↑J^2*↑c^2*↑K*h₃ +
      (↑u-↑J*↑c*↑K+↑J*(2*↑c+↑t))*h₄ + ↑J*↑c*↑t*h₅ +
      (↑u-↑J*↑c*↑K+↑J*(2*↑c+↑t))*h₆
  apply le_trans (Nat.le_of_dvd (by positivity) h₁)
  have hm₀ : 0 < max c t := by omega
  have hu' : u≤J*max c t := by
    apply le_trans _ (Nat.mul_le_mul_left J (le_max_right c t))
    omega
  calc
    _ ≤ (J*max c t)^2+J*(2*max c t+max c t)*(J*max c t)+J^2*max c t*max c t := by
      gcongr <;> omega
    _ ≤ _ := by nlinarith only [show 0<J^2*(max c t)^2 by positivity]

end A211384Bridge.SharedHalf
