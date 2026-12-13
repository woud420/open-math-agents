import A211384BridgeFourthSize

/-!
# Ruling out large upper fourth powers
-/

namespace A211384Bridge.Fourth
open A211384ABC
set_option maxHeartbeats 2600000

variable {X F K H u n D w t z k J : ℕ}

private theorem remainder (h : Big u X H D n)
    (h₁ : w*u+t=(H+1)*D) (h₂ : t*u+w=(H+1)*n)
    (hw : 0<w) (ht : 0<t)
    (hz : 0<z) (hz' : z*H=(n-w)^2+D*t)
    (hJ : 0<J) (hJ' : J*H≤t^2)
    (hk : 0<k) (hk' : k*H ≤ J^2+2*n*w*J+n*w^3) :
    10000*L z≤24*L H ∧ 10000*L k≤50*L H := by
  have hd := h.hd
  have hn := h.hn
  have hH := Nat.zero_lt_one.trans h.hh
  obtain ⟨h₃,h₄,h₅,_⟩ := heights h h₁ h₂ hw ht
  have h₆ := lmono (Nat.mul_pos hJ hH) hJ'
  rw [lmul hJ hH,lpow] at h₆
  norm_num at h₆
  have h₇ := lmono (Nat.mul_pos hz hH) (show z*H≤2*max (n^2) (D*t) by
    have := Nat.pow_le_pow_left (Nat.sub_le n w) 2
    omega)
  rw [lmul hz hH,lmul (by decide) (by positivity)] at h₇
  constructor
  · rcases le_total (n^2) (D*t) with he|he
    · rw [max_eq_right he,lmul hd ht] at h₇
      linarith only [h₇,h₄,h.hD,h.hl,lpos h.hh]
    rw [max_eq_left he,lpow] at h₇
    norm_num at h₇
    linarith only [h₇,h₅,h.hl,lpos h.hh]
  have h₈ := lmono (Nat.mul_pos hk hH) (show k*H≤4*max (J^2) (max (n*w*J) (n*w^3)) by
    rw [show 2*n*w*J=2*(n*w*J) by ring] at hk'
    omega)
  rw [lmul hk hH,lmul (by decide) (by positivity),
    show L 4=2*L 2 by simpa using lpow 2 2] at h₈
  rcases le_total (max (n*w*J) (n*w^3)) (J^2) with he|he
  · rw [max_eq_left he,lpow] at h₈
    norm_num at h₈
    linarith only [h₈,h₆,h₄,h.hl,lpos h.hh]
  rw [max_eq_right he] at h₈
  rcases le_total (n*w^3) (n*w*J) with he|he
  · rw [max_eq_left he,lmul (by positivity) hJ,lmul hn hw] at h₈
    linarith only [h₈,h₆,h₄,h₃,h₅,h.hl,lpos h.hh]
  rw [max_eq_right he,lmul hn (by positivity),lpow] at h₈
  norm_num at h₈
  linarith only [h₈,h₅,h₃,h.hl,lpos h.hh]

theorem large (h : Big u X H D n) (hf : 0<F) (he : u^2=F+1) (hx : X=K*F+1) :
    False := by
  obtain ⟨hn,hd,_⟩ := small h
  obtain ⟨w,t,hw,ht,_,_,h₁,h₂,h₃⟩ := quotients hf he hx h.hv hn hd
  obtain ⟨hn₁,hn₂,hn₃,hw₀⟩ := narrow h h₁ h₂ h₃ hw ht
  obtain ⟨J,hJ,hJ₀,hJ₁⟩ := size_J h₁ h₂ h.hu hn₃
  obtain ⟨h₄,z,hz,hz'⟩ := second h₁ h₂ h₃ ht h.hd (by omega)
  obtain ⟨k,hk,hk₀,hk₁⟩ := carry h₄ hz' hw hn₁ hn₂ hJ₀
  obtain ⟨h₅,h₆⟩ := remainder h h₁ h₂ hw ht hz hz' hJ hJ₁ hk hk₁
  let M := max 100 (max D (max z k))
  have hm : 100≤M := le_max_left ..
  have hm₀ : 0<M := by omega
  have hm₁ : D≤M := by unfold M;omega
  have hm₂ : k≤M := by unfold M;omega
  have hm₃ : z≤M := by unfold M;omega
  have hm₄ : 10000*L M ≤ 50*L H := by
    rcases show M=100 ∨ M=D ∨ M=k ∨ M=z by unfold M;omega with him|him|him|him <;>
      rw [him]
    · have ha := lmono (by decide : 0<(100:ℕ)) (by decide : 100≤2^7)
      rw [lpow] at ha
      norm_num at ha
      linarith only [ha,h.hl,lpos h.hh]
    · linarith only [h.hD,lpos h.hh]
    · exact h₆
    linarith only [h₅,lpos h.hh]
  have hm₅ : M^20≤w := by
    by_contra! ha
    have hb := lmono hw ha.le
    rw [lpow] at hb
    norm_num at hb
    linarith only [hw₀,hb,hm₄,lpos h.hh]
  have hz₀ : (z:ℤ)*H=(n-w:ℤ)^2+D*t := by
    zify [show w≤n by omega] at hz'
    exact hz'
  have hk₂ : (k:ℤ)+z*w^2=D^2*(D*t-n*w:ℤ) := by
    zify at hk₀ hJ₀
    rw [hJ₀,add_sub_cancel_left]
    exact hk₀
  exact exclude (M:=(M:ℤ)) (by omega) (by have := h.hd;omega)
    (by omega) (by omega) (by omega) (by rw [abs_of_nonneg (by positivity)];omega)
    (by omega) (by exact_mod_cast hm₅) h₄ hz₀ hk₂

#print axioms large

end A211384Bridge.Fourth
