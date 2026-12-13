import A211384CompositeSharp

/-!
# The step at the third cyclotomic polynomial

Write E=a(p²+p)/X and J=a(p²+p+1)−a(p²+p), with X=Y+1=a(p).
In the small quotient branch one has
    (XE+J)b=Y(XH+1),  Ec=Y(X+g).
Then bJ=kX+Y and bE+k=YH. Also d=b−c is nonnegative and
d≤w+t. Reducing ck modulo Y, multiplying by J, gives
    Y | k(k−dJ).
The bounds force this product to vanish when J is small. This yields
H∣E, hence H∣Y(X+g), which was excluded by the resultant.
-/

namespace A211384Composite
set_option maxHeartbeats 1700000

variable {T Y g w t H J E b c k d : ℕ}

private theorem small_vars (hT : 5≤T) (hy : T^5 ≤ Y)
    (hg : 32*g≤T^3) (hw : 32*w≤T^3) (ht : 0<t) (he : g*w=1+t*Y)
    (hH : H=Y+g+w+t) (hE : Y+1+g ≤ E)
    (hb : (Y+1)*E*b+J*b=Y*((Y+1)*H+1)) (hc : E*c=Y*(Y+1+g))
    (hk : J*b=(Y+1)*k+Y) (hJ : J≤T) :
    k≤2*J ∧ E*b+k=Y*H ∧ c≤b ∧ b≤c+(w+t) := by
  obtain ⟨ht',_,h₀⟩ := sharp_constraints hT hy hg hw ht he
  have hy₀ : 0<Y := (pow_pos (by omega : 0<T) 5).trans_le hy
  have hg₀ : 0<g := Nat.pos_of_mul_pos_right (show 0<g*w by omega)
  have hw₀ : 0<w := Nat.pos_of_mul_pos_left (show 0<g*w by omega)
  have h₁ : E*b+k=Y*H := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos Y)
    nlinarith only [hb,hk]
  have h₂ : b≤2*Y := by
    apply Nat.le_of_mul_le_mul_left _ hy₀
    have h₃ := Nat.mul_le_mul_right b (show Y≤E by omega)
    have h₄ := Nat.mul_le_mul_left Y (show H≤2*Y by omega)
    omega
  have h₃ : k≤2*J := by
    apply Nat.le_of_mul_le_mul_left _ hy₀
    nlinarith only [Nat.mul_le_mul_left J h₂,hk,Nat.zero_le k,hy₀]
  have ht₁ : 2*T ≤ Y := by
    apply le_trans _ hy
    rw [mul_comm,pow_succ']
    exact Nat.mul_le_mul_left _ ((show 2≤T by omega).trans (Nat.le_self_pow (by decide) _))
  refine ⟨h₃,h₁,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0<E by omega)
    have h₄ := Nat.mul_le_mul_left Y (show Y+1+g+1≤H by omega)
    rw [mul_add,mul_one] at h₄
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<E by omega)
  rw [mul_add,hc]
  have h₄ := Nat.mul_le_mul_right (w+t) (show Y≤E by omega)
  nlinarith only [h₁,h₄,congrArg (Y*·) hH,Nat.zero_le k,hy₀]

private theorem small_mod (hT : 5≤T) (hy : T^5 ≤ Y)
    (hJ : J≤T) (hk : k≤2*J) (hd : 16*d≤T^3)
    (hb : (c+d)*J=(Y+1)*k+Y) (hc : Y∣c*k) :
    k=0 ∨ k=d*J := by
  have hT₀ : 0<T := by omega
  have h₀ : k^2 ≡ d*J*k [MOD Y] := by
    have h₁ : c*k*J+d*J*k = k^2 + Y*((k+1)*k) := by
      nlinarith only [congrArg (·*k) hb]
    have h₂ := congrArg (Nat.cast (R:=ZMod Y)) h₁
    rw [Nat.cast_add,Nat.cast_mul (c*k),Nat.cast_add (k^2),Nat.cast_mul Y,
      ZMod.natCast_self,zero_mul,(ZMod.natCast_eq_zero_iff ..).mpr hc,zero_mul,
      zero_add,add_zero] at h₂
    exact (ZMod.natCast_eq_natCast_iff ..).mp h₂.symm
  have h₁ : k^2<Y := by
    apply lt_of_lt_of_le _ hy
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (show k≤2*T by omega) 2)
    rw [mul_pow,show 5=3+2 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (show 2^2<T by omega)
      (Nat.le_self_pow (by decide) _)) (by positivity)
  have h₂ : d*J*k < Y := by
    apply lt_of_lt_of_le _ hy
    have h₃ := Nat.mul_le_mul (Nat.mul_le_mul hd hJ) (show k≤2*T by omega)
    nlinarith only [h₃,pow_pos hT₀ 5]
  have h₃ := h₀.eq_of_lt_of_lt h₁ h₂
  rw [sq] at h₃
  by_cases hh : k=0
  · exact Or.inl hh
  exact Or.inr (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hh) h₃)

theorem sharp_phi (hT : 5≤T) (hy : T^5 ≤ Y)
    (hg : 32*g≤T^3) (hw : 32*w≤T^3) (ht : 0<t) (he : g*w=1+t*Y)
    (hH : H=Y+g+w+t) (hE : Y+1+g ≤ E)
    (hB : (Y+1)*E+J∣Y*((Y+1)*H+1)) (hC : E∣Y*(Y+1+g)) :
    T<J := by
  by_contra! hJ
  obtain ⟨b,hb⟩ := hB
  obtain ⟨c,hc⟩ := hC
  have hT₀ : 0<T := by omega
  have hy₀ : 0<Y := (pow_pos hT₀ 5).trans_le hy
  have hb₀ : J*b ≡ Y [MOD Y+1] := by
    have h₁ : (Y+1)*E+J ≡ J [MOD Y+1] :=
      (dvd_mul_right (Y+1) E).modEq_zero_nat.add_right J |>.trans (by rw [zero_add])
    have h₂ : (Y+1)*H+1 ≡ 1 [MOD Y+1] :=
      (dvd_mul_right (Y+1) H).modEq_zero_nat.add_right 1
    simpa using ((h₁.mul_right b).symm.trans
      (by rw [←hb] : ((Y+1)*E+J)*b ≡ Y*((Y+1)*H+1) [MOD Y+1])).trans (h₂.mul_left Y)
  have hb₁ : Y≤J*b := by
    by_contra! h
    exact h.ne (hb₀.eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hb₁).mp hb₀.symm
  have hk₀ : J*b=(Y+1)*k+Y := by omega
  rw [add_mul ((Y+1)*E) J b] at hb
  obtain ⟨hk',h₁,h₂,h₃⟩ := small_vars hT hy hg hw ht he hH hE hb.symm hc.symm hk₀ hJ
  have h₄ : Y∣c*k := by
    have h₅ : c*(E*b+k)=Y*(c*H) := by rw [h₁];ring
    rw [mul_add,←mul_assoc,mul_comm c E,←hc] at h₅
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right Y (Y+1+g)) b)).mp
      (by rw [h₅];exact dvd_mul_right ..)
  obtain ⟨d,hdb⟩ := Nat.exists_eq_add_of_le h₂
  have ht' := (sharp_constraints hT hy hg hw ht he).1
  have h₅ : 32*T≤T^3 := by
    have h₆ : 1≤w := Nat.pos_of_mul_pos_left (show 0<g*w by omega)
    have h₇ : 32*t*T^2≤w := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hT₀ 3)
      calc
        _ = 32*(t*T^5) := by ring
        _ ≤ 32*(t*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy)
        _ ≤ 32*(g*w) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hg
    have h₈ := Nat.mul_le_mul (show 32≤32*t by omega) (Nat.le_self_pow (by decide : 2≠0) T)
    omega
  have hk₁ : k=0 := by
    have h₆ := small_mod hT hy hJ hk' (by omega : 16*d≤T^3)
      (by rw [←hdb,mul_comm];exact hk₀) h₄
    rcases h₆ with h|h
    · exact h
    by_contra hh
    have h₇ : 0<d := Nat.pos_of_mul_pos_right (show 0<d*J by omega)
    have h₈ := Nat.le_mul_of_pos_left J h₇
    have h₉ : b≤H := by
      apply Nat.le_of_mul_le_mul_left _ hy₀
      exact (Nat.mul_le_mul_right b (show Y≤E by omega)).trans (by omega)
    have h₁₀ : (H-Y)*J < Y := by
      apply lt_of_lt_of_le _ hy
      have h₁₀ := Nat.mul_le_mul (show H-Y≤T^3 by omega) hJ
      rw [←pow_succ,show 3+1=4 by decide] at h₁₀
      exact h₁₀.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))
    rw [Nat.sub_mul] at h₁₀
    have h₁₁ := Nat.mul_le_mul_right J h₉
    have h₁₂ := Nat.mul_le_mul_left (Y+1) (show J≤k by omega)
    rw [mul_comm J b] at hk₀
    rw [add_mul,one_mul] at h₁₂
    omega
  rw [hk₁,mul_zero,zero_add] at hk₀
  rw [hk₁,add_zero,←hk₀,mul_right_comm J] at h₁
  have h₆ : E=J*H := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left
    (show 0<J*b by omega)) h₁
  have h₇ : H∣Y*(Y+1+g) := by
    rw [hc,h₆]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact sharp_resultant hT hy hg hw ht he hH h₇

end A211384Composite

#print axioms A211384Composite.sharp_phi
