import A211384BridgeHalf

/-!
# A small quadratic residue at a fresh divisor

Let E divide V=XH+1, suppose X=K(E−1)+1 and E is coprime to H+1.
Then Et=HK−H−1 and (H+1)m=D(K+t) for positive integers t,m.
The lower twist gives (4m−D(3t+2))² ≡ D²(t²+4) mod H−1.
Equality is impossible since t²+4 is never square for t>0.
-/

namespace A211384Bridge.Fresh
open A211384ABC
set_option maxHeartbeats 2200000

variable {X H E K D t m : ℕ}

private theorem gap {a : ℕ} (hd : 0<D) (ht : 0<t) (he : a^2=D^2*(t^2+4)) : False := by
  obtain ⟨b,hb⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show D^2 ∣ a^2 from ⟨_,he⟩)
  rw [hb,mul_pow] at he
  have h := Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) he
  have h₁ : t<b := by nlinarith
  by_cases h₂ : t=1
  · subst t
    by_cases h₃ : b=2
    · subst b;norm_num at h
    nlinarith [show 3≤b by omega]
  nlinarith only [show 2≤t by omega,h,Nat.pow_le_pow_left (show t+1≤b by omega) 2]

theorem quadratic (hh : 1<H) (hd : 0<D) (ht : 0<t)
    (hx : X+K=K*E+1) (ht' : E*t+(H+1)=H*K)
    (hm : D*(K+t)=(H+1)*m) (hu : H-1 ∣ D*X) :
    H-1 ≤ (16*max m (D*t))^2 := by
  let y : ℤ := 4*(m:ℤ)-D*(3*(t:ℤ)+2)
  have h₀ : y.natAbs^2 ≡ D^2*(t^2+4) [MOD H-1] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    let hc := fun x : ℕ => (x:ZMod (H-1))
    have h₁ := congrArg hc hx
    have h₂ := congrArg hc ht'
    have h₃ := congrArg hc hm
    have h₄ := (ZMod.natCast_eq_zero_iff ..).mpr hu
    have h₅ : (H:ZMod (H-1))=1 := by
      have h := congrArg hc (show H=H-1+1 by omega)
      unfold hc at h
      rw [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add] at h
      exact h
    unfold hc at h₁ h₂ h₃
    rw [← Int.cast_natCast (R:=ZMod (H-1)) (y.natAbs^2),Nat.cast_pow,Int.natCast_natAbs,
      sq_abs]
    unfold y
    push_cast at *
    rw [h₅] at h₂ h₃
    linear_combination -4*↑D^2*↑t*h₁ - 4*↑D^2*↑K*h₂ -
      2*(4*↑m-↑D*(3*↑t+2)+2*↑D*↑K-↑D*(↑t+2))*h₃ + 4*↑D*↑t*h₄
  by_contra! h
  apply gap hd ht
  apply h₀.eq_of_lt_of_lt _ _
  · apply lt_of_le_of_lt _ h
    apply Nat.pow_le_pow_left
    have h₁ : m ≤ max m (D*t) := le_max_left ..
    have h₂ : D*t ≤ max m (D*t) := le_max_right ..
    have h₃ : D≤D*t := Nat.le_mul_of_pos_right _ ht
    zify at h₁ h₂ h₃ ⊢
    rw [abs_le]
    unfold y
    constructor <;> linarith
  apply lt_of_le_of_lt _ h
  have h₁ : D*t ≤ max m (D*t) := le_max_right ..
  have h₂ : D≤D*t := Nat.le_mul_of_pos_right _ ht
  nlinarith only [Nat.pow_le_pow_left h₁ 2,Nat.pow_le_pow_left h₂ 2,sq_nonneg D]

theorem quotients (hh : 1<H) (hk : 1<K) (hd : 0<D)
    (hx : X+K=K*E+1) (hc : E.Coprime (H+1))
    (he : E∣X*H+1) (hv : H+1∣D*(X*H+1)) :
    ∃ t m : ℕ, 0<t ∧ 0 < m ∧ E*t+(H+1)=H*K ∧ D*(K+t)=(H+1)*m := by
  have h₀ : H+1<H*K := by nlinarith [Nat.mul_le_mul_left H (show 2≤K by omega)]
  have h₁ : E*(H*K)=X*H+1+(H*K-(H+1)) := by
    have h₁ : H*K-(H+1)+(H+1)=H*K := Nat.sub_add_cancel h₀.le
    symm;linear_combination H*hx+h₁
  obtain ⟨t,ht⟩ := (Nat.dvd_add_right he).mp (show E∣X*H+1+(H*K-(H+1)) by
    rw [←h₁];exact dvd_mul_right ..)
  have ht₀ : 0<t := Nat.pos_of_mul_pos_left
    (show 0<E*t by rw [←ht];exact Nat.sub_pos_of_lt h₀)
  have ht' : E*t+(H+1)=H*K := by rw [←ht,Nat.sub_add_cancel h₀.le]
  have h₂ : H+1∣D*(K+t) := by
    apply hc.symm.dvd_of_dvd_mul_left
    have h₃ : E*(D*(K+t))+D*(X*H+1)=(H+1)*(E*D*K) := by
      rw [ht] at h₁
      symm;linear_combination D*h₁
    exact (Nat.dvd_add_left hv).mp (by rw [h₃];exact dvd_mul_right ..)
  obtain ⟨m,hm⟩ := h₂
  exact ⟨t,m,ht₀,Nat.pos_of_mul_pos_left (show 0<(H+1)*m by rw [←hm];positivity),ht',hm⟩

end A211384Bridge.Fresh
