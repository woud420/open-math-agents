import A211384BridgeSquareCommon

/-!
# An upper square divisor forces an exact identity or a size bound

Write E=F+1, Y=K F, X=Y+1, V=XH+1. If E² divides the
upper twist B f⁶, either V=(H+1)E², or E³≤8D²XH.
-/

namespace A211384Bridge.UpperPower
open A211384ABC
set_option maxHeartbeats 2300000

variable {H X E F K n D A B c f : ℕ}

theorem alternative (z : Twisted H X D A B c f) (he : E=F+1)
    (hf : 0<F) (hx : X=K*F+1) (hd : E^2 ∣ B*f^6) :
    E^3≤8*D^2*X*H ∨ X*H+1=(H+1)*E^2 := by
  obtain ⟨n,hn⟩ := hd
  have h₀ := z.hv
  rw [hn,mul_comm (E^2)] at h₀
  by_cases hne : n=D
  · right
    apply Nat.eq_of_mul_eq_mul_left z.hd
    rw [h₀,hne]
    ring
  have h₁ : E ≡ 1 [MOD F] := by rw [he];simp
  have h₂ : X ≡ 1 [MOD F] := by rw [hx];simp
  have h₃ := ((h₂.mul_right H).add_right 1).mul_left D
  rw [h₀,one_mul] at h₃
  have h₄ := (((h₁.pow 2).mul_left n).mul_left (H+1)).symm.trans h₃
  rw [one_pow,mul_one,mul_comm (H+1)] at h₄
  have h₅ : F ≤ max n D*(H+1) := by
    rcases (show n≠D from hne).lt_or_gt with h|h
    · rw [max_eq_right h.le]
      exact (Nat.le_of_dvd (Nat.sub_pos_of_lt
        (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos H))) h₄.dvd').trans (Nat.sub_le ..)
    rw [max_eq_left h.le]
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt
      (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos H))) h₄.symm.dvd').trans (Nat.sub_le ..)
  have h₆ : E^2≤2*D*X := by
    have h₆ : 0<n := Nat.pos_of_mul_pos_left (show 0<E^2*n by
      rw [←hn];exact Nat.mul_pos z.pos.2.2.1 (pow_pos z.pos.2.2.2.2 _))
    have h₉ : E^2≤2*D*X := by
      have := z.heights.2.2.2
      rw [hn] at this
      exact (Nat.le_mul_of_pos_right (E^2) h₆).trans (by linarith only [this])
    exact h₉
  left
  have h₇ : E≤4*(max n D*H) := by
    have hh := z.hh
    have h₇ := Nat.mul_le_mul_left (max n D) (show H+1≤2*H by omega)
    linarith only [h₅,h₇,he,hf]
  have h₈ : E^2*(max n D)≤2*D^2*X := by
    rcases le_total n D with h|h
    · rw [max_eq_right h]
      linarith only [Nat.mul_le_mul_right D h₆]
    rw [max_eq_left h,←hn]
    linarith only [z.heights.2.2.2,Nat.mul_le_mul_right (2*X) (Nat.le_self_pow (by decide : 2≠0) D)]
  calc
    _ = E^2*E := by ring
    _ ≤ E^2*(4*(max n D*H)) := Nat.mul_le_mul_left _ h₇
    _ = 4*(E^2*max n D)*H := by ring
    _ ≤ 4*(2*D^2*X)*H := by gcongr
    _ = 8*D^2*X*H := by ring

theorem structure_eq (he : E=F+1) (hf : 0<F)
    (hx : X=K*F+1) (hh : 1<H) (hv : X*H+1=(H+1)*E^2) :
    ∃ m : ℕ, 0 < m ∧ E+1=m*H ∧ K=m*(H+1) ∧ K=E+m+1 ∧ E^2≤X := by
  have h₀ : H*K=(H+1)*(E+1) := by
    apply Nat.eq_of_mul_eq_mul_right hf
    rw [he,hx] at hv
    rw [he]
    linarith only [hv]
  have h₁ : H ∣ E+1 := by
    apply (Nat.dvd_add_right (dvd_mul_right H (E+1))).mp
    rw [←add_one_mul,←h₀]
    exact dvd_mul_right ..
  obtain ⟨m,hm⟩ := h₁
  have h₂ := Nat.pos_of_mul_pos_left (show 0<H*m by omega)
  have h₃ : K=m*(H+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<H by omega)
    rw [h₀,hm]
    ring
  have h₄ : K=E+m+1 := by
    rw [h₃,mul_add,mul_one,mul_comm m H,←hm]
    omega
  refine ⟨m,h₂,by rw [mul_comm];exact hm,h₃,h₄,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0<H by omega)
  linarith only [hv,show 1≤E^2 from one_le_pow₀ (by omega)]

theorem large_structure (z : Twisted H X D A B c f)
    (he : E=F+1) (hf : 0<F) (hx : X=K*F+1)
    (hd : E^2 ∣ B*f^6) (hl : 100000*L 2≤L H)
    (hX : 999*L H < 334*L X) (hY : 332*L X < 1000*L H) :
    E^20<X^9 ∨ ∃ m : ℕ, 0 < m ∧ E+1=m*H ∧ K=m*(H+1) ∧ K=E+m+1 ∧
      E^2≤X ∧ X*H+1=(H+1)*E^2 ∧ 48*L H<100*L m ∧ 100*L m<51*L H := by
  have h₀ := z.hh
  have hD := z.hd
  have h₁ := z.pos.1
  have hH : 0<H := by omega
  have hE : 0<E := by omega
  have hP : 0<X := by omega
  rcases alternative z he hf hx hd with h|h
  · left
    have h₂ := lmono (pow_pos hE 3) h
    have h₃ := lmono (pow_pos hD 100) z.ht
    rw [lpow,lmul (by positivity) hH,lmul (by positivity) hP,
      lmul (by decide) (by positivity),show (8:ℕ)=2^3 by decide,lpow,lpow] at h₂
    rw [lpow] at h₃
    by_contra! hn
    have h₄ := lmono (pow_pos hP 9) hn
    rw [lpow,lpow] at h₄
    norm_num at h₂ h₃ h₄
    linarith only [h₂,h₃,h₄,hX,hl,lpos h₀]
  obtain ⟨m,hm,hmH,hK,hK',hE'⟩ := structure_eq he hf hx h₀ h
  have h₃ : X≤2*E^2 := by
    apply Nat.le_of_mul_le_mul_right _ hH
    linarith only [h,Nat.mul_le_mul_right (E^2) (show H+1≤2*H by omega)]
  have h₄ := lmono hP h₃
  have h₅ := lmono (pow_pos hE 2) hE'
  have h₆ := lmono (Nat.mul_pos hm hH) (show m*H≤2*E by omega)
  have h₇ := lmono hE (show E ≤ m*H by omega)
  rw [lmul (by decide) (by positivity),lpow] at h₄
  rw [lpow] at h₅
  rw [lmul hm hH,lmul (by decide) hE] at h₆
  rw [lmul hm hH] at h₇
  norm_num at h₄ h₅
  exact .inr ⟨m,hm,hmH,hK,hK',hE',h,
    by linarith only [h₄,h₇,hl,hX,lpos h₀],
    by linarith only [h₅,h₆,hl,hY,lpos h₀]⟩

#print axioms large_structure

end A211384Bridge.UpperPower
