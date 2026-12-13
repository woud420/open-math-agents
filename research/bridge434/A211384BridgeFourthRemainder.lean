import A211384BridgeFourthGap

/-!
# Two adjacent remainders for a fourth power

Write E=u² and X=K(E−1)+1. If D(XH+1)=(H+1)n u³ then
t=(H+1)(nu−D)/(u²−1) and w=(H+1)(Du−n)/(u²−1)
are integers. Their exact relations give two small remainders
z and k when u is near the top of its possible range.
-/

namespace A211384Bridge.Fourth
set_option maxHeartbeats 2200000

variable {X F K H u n D w t z : ℕ}

theorem quotients (hf : 0<F) (he : u^2=F+1) (hx : X=K*F+1)
    (hv : D*(X*H+1)=(H+1)*n*u^3) (hn : n<D*u) (hd : D<n*u) :
    ∃ w t : ℕ, 0<w ∧ 0<t ∧
      w*F=(H+1)*(D*u-n) ∧ t*F=(H+1)*(n*u-D) ∧
      w*u+t=(H+1)*D ∧ t*u+w=(H+1)*n ∧ D*K*H=(H+1)*n*u+t := by
  have h₀ : (H+1)*(n*u) ≡ (H+1)*D [MOD F] := by
    have h₀ : X ≡ 1 [MOD F] := by rw [hx];simp
    have h₁ := ((h₀.mul_right H).add_right 1).mul_left D
    rw [hv,one_mul,mul_comm D,show u^3=u*u^2 by ring,he] at h₁
    exact (show (H+1)*(n*u) ≡ (H+1)*n*(u*(F+1)) [MOD F] by
      rw [show (H+1)*n*(u*(F+1))=(H+1)*(n*u)*F+(H+1)*(n*u) by ring];simp).trans h₁
  have h₁ := (h₀.mul_right u).symm
  rw [mul_assoc,mul_assoc,mul_assoc n,←sq,he] at h₁
  have h₂ : (H+1)*(D*u) ≡ (H+1)*n [MOD F] := by
    apply h₁.trans
    rw [show (H+1)*(n*(F+1))=(H+1)*n*F+(H+1)*n by ring];simp
  have h₃ := h₂.symm.dvd'
  have h₄ := h₀.symm.dvd'
  rw [←Nat.mul_sub] at h₃ h₄
  obtain ⟨w,hw⟩ := h₃
  obtain ⟨t,ht⟩ := h₄
  have hw₀ : 0<w := Nat.pos_of_mul_pos_left (show 0<F*w by
    rw [←hw];exact Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hn))
  have ht₀ : 0<t := Nat.pos_of_mul_pos_left (show 0<F*t by
    rw [←ht];exact Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hd))
  refine ⟨w,t,hw₀,ht₀,by rw [mul_comm];exact hw.symm,by rw [mul_comm];exact ht.symm,?_,?_,?_⟩
  all_goals
    have h₅ : F*w+(H+1)*n=(H+1)*(D*u) := by rw [←hw,←mul_add,Nat.sub_add_cancel hn.le]
    have h₆ : F*t+(H+1)*D=(H+1)*(n*u) := by rw [←ht,←mul_add,Nat.sub_add_cancel hd.le]
    apply Nat.eq_of_mul_eq_mul_left hf
  · linear_combination u*h₅+h₆+D*(H+1)*he
  · linear_combination h₅+u*h₆+n*(H+1)*he
  · rw [hx,show u^3=u^2*u by ring,he] at hv
    linear_combination hv-h₆

theorem second (h₁ : w*u+t=(H+1)*D) (h₂ : t*u+w=(H+1)*n)
    (h₃ : D*K*H=(H+1)*n*u+t)
    (ht' : 0<t) (hD : 0<D) (hw' : w<n) :
    (t:ℤ)^2-w^2=(D*t-n*w:ℤ)*(H+1) ∧
    ∃ z : ℕ, 0<z ∧ z*H=(n-w)^2+D*t := by
  constructor
  · zify at h₁ h₂
    linear_combination t*h₁-w*h₂
  have h₄ : H ∣ (n-w)^2+D*t := by
    have h₀ := congrArg (fun x : ℕ => (x:ZMod H)) h₃
    have h₅ := congrArg (fun x : ℕ => (x:ZMod H)) h₂
    have h₆ := congrArg (fun x : ℕ => (x:ZMod H)) h₁
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast [Nat.cast_sub hw'.le] at *
    simp only [ZMod.natCast_self,mul_zero,zero_add,one_mul] at h₀ h₅ h₆
    linear_combination -(↑n-↑w)*h₅ - (↑t)*h₆ - (↑t)*h₀
  obtain ⟨z,hz⟩ := h₄
  exact ⟨z,Nat.pos_of_mul_pos_left (show 0<H*z by rw [←hz];positivity),by rw [hz,mul_comm]⟩

end A211384Bridge.Fourth
