import A211384BridgeNonexact
import A211384BridgePowerTwist

/-!
# The upper square divisor away from exact equality

The two integer remainders in the exceptional square equation
would be too small if E were at least H^(1249/1000).
-/

namespace A211384Bridge.UpperRemainder
open A211384ABC
set_option maxHeartbeats 2200000

variable {X H E F K D n w z b : ℕ}

structure Big (E X H D : ℕ) : Prop where
  hh : 1<H
  hx : 0<X
  hd : 0<D
  he : 0<E
  hl : 100000*L 2≤L H
  hX : 100000*L X≤300001*L H
  hD : 100000*L D≤L H
  hE : 1249*L H≤1000*L E

theorem offset (h : Big E X H D)
    (he : E=F+1) (hx : X=K*F+1) (hn : n≠D)
    (hv : D*(X*H+1)=(H+1)*n*E^2) :
    D<n ∧ ∃ w : ℕ, 0<w ∧ D+w≤n ∧ w*F=(H+1)*(n-D) := by
  have h₀ : E>4*H*D := by
    by_contra! h₀
    have h₁ := lmono h.he h₀
    rw [lmul (Nat.mul_pos (by decide) (by have := h.hh;omega)) h.hd,
      lmul (by decide) (by have := h.hh;omega),show L 4=2*L 2 by simpa using lpow 2 2] at h₁
    linarith only [h₁,h.hD,h.hE,h.hl,lpos h.hh]
  have h₁ := h.hh
  have h₂ := h.hd
  have h₃ := Nat.mul_le_mul_right D (show 2*(H+1)≤4*H by omega)
  have h₄ : H+1≤(H+1)*D := Nat.le_mul_of_pos_right _ h₂
  have h₅ : (H+1)*D<F := by rw [mul_assoc] at h₃;omega
  obtain ⟨h₆,h₇⟩ := first he hx hv
  have h₈ : D<n := by
    by_contra! h
    have h₉ := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne h hn) (show 0<H+1 by omega)
    have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt h₉) h₇
    omega
  rw [←Nat.mul_sub] at h₆
  obtain ⟨w,hw⟩ := h₆
  have hw' := Nat.pos_of_mul_pos_left (show 0<F*w by
    rw [←hw];exact Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt h₈))
  refine ⟨h₈,w,hw',?_,by rw [mul_comm];exact hw.symm⟩
  have ha := Nat.mul_le_mul_right (n-D) (show H+1≤F by omega)
  rw [hw] at ha
  have hb := Nat.le_of_mul_le_mul_left ha (show 0<F by omega)
  omega

theorem sizes (h : Big E X H D)
    (he : E=F+1) (hn : D<n) (hv : D*(X*H+1)=(H+1)*n*E^2)
    (hw : w*F=(H+1)*(n-D)) (hw' : 0<w) (hw₀ : D+w≤n)
    (hz : (n+w)^2=n*D+z*H) (hz' : 0<z) :
    10000*L n≤5021*L H ∧ 10000*L w≤2532*L H ∧
    10000*L z≤43*L H ∧ 24*L H≤100*L w := by
  have h₀ := h.hh
  have h₁ := h.hx
  have h₂ := h.hd
  have h₃ := h.he
  have h₄ : 0<n := by omega
  have h₅ : 0<H := by omega
  have h₆ : 0<F := Nat.pos_of_mul_pos_left (show 0<w*F by rw [hw]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hn))
  have h₇ : n*E^2≤D*X := by
    apply Nat.le_of_mul_le_mul_left _ (show H+1>0 by omega)
    rw [←mul_assoc,←hv,mul_comm (H+1),mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [mul_add,mul_one];omega)
  have h₈ := lmono (Nat.mul_pos h₄ (pow_pos h₃ _)) h₇
  rw [lmul h₄ (pow_pos h₃ _),lpow,lmul h₂ h₁] at h₈
  norm_num at h₈
  have h₉ : 10000*L n≤5021*L H := by
    linarith only [h₈,h.hD,h.hE,h.hX,lpos h₀]
  have h₁₀ : w*E≤4*H*n := by
    have ha := Nat.mul_le_mul_left w (show E≤2*F by omega)
    have hb := Nat.mul_le_mul (show H+1≤2*H by omega) (Nat.sub_le n D)
    linarith only [ha,hb,hw]
  have h₁₁ := lmono (Nat.mul_pos hw' h₃) h₁₀
  rw [lmul hw' h₃,lmul (by positivity) h₄,lmul (by decide) h₅,
    show L 4=2*L 2 by simpa using lpow 2 2] at h₁₁
  have h₁₂ : 10000*L w≤2532*L H := by
    linarith only [h₁₁,h₉,h.hE,h.hl,lpos h₀]
  have h₁₃ : z*H≤(2*n)^2 := by
    exact (show z*H≤(n+w)^2 by omega).trans (Nat.pow_le_pow_left (by omega) 2)
  have h₁₄ := lmono (Nat.mul_pos hz' h₅) h₁₃
  rw [lmul hz' h₅,lpow,lmul (by decide) h₄] at h₁₄
  norm_num at h₁₄
  have h₁₅ : 0≤L z := by simpa [L] using lmono (by decide : 0<(1:ℕ)) hz'
  refine ⟨h₉,h₁₂,by linarith only [h₉,h₁₄,h.hl,lpos h₀],?_⟩
  have h₁₆ : 2*D≤n := by
    by_contra! ha
    have hb := lmono h₄ ha.le
    rw [lmul (by decide) h₂] at hb
    linarith only [hb,h₁₄,h₁₅,h.hD,h.hl,lpos h₀]
  have h₁₇ : H*n≤2*w*E := by
    have ha := Nat.mul_le_mul (show H≤H+1 by omega) (show n≤2*(n-D) by omega)
    rw [he]
    linarith only [ha,hw,hw']
  have h₁₈ := lmono (Nat.mul_pos h₅ h₄) h₁₇
  rw [lmul h₅ h₄,lmul (by positivity) h₃,lmul (by decide) hw'] at h₁₈
  linarith only [h₁₈,h₈,h₁₄,h₁₅,h.hX,h.hD,h.hl,lpos h₀]


theorem size_b (h : Big E X H D)
    (hn : D<n) (hw' : 0<w) (hw₀ : D+w≤n)
    (hb : rem n w D z=b*(H-1)) (hb' : 0<b)
    (hn' : 10000*L n≤5021*L H) (hw₁ : 10000*L w≤2532*L H)
    (hz₀ : 10000*L z≤43*L H) (hw₂ : 24*L H≤100*L w) :
    10000*L b≤86*L H := by
  have h₀ := h.hh
  have h₁ : 0<n := by omega
  have h₂ : 0<H := by omega
  have h₃ : z≤w^2 := by
    by_contra! he
    have h₃ := lmono (pow_pos hw' _) he.le
    rw [lpow] at h₃
    norm_num at h₃
    linarith only [h₃,hz₀,hw₂,lpos h₀]
  have h₄ : rem n w D z ≤ 64*n*w^2 := by
    unfold rem
    have ha := Nat.mul_le_mul_right (w^2) (show w≤n by omega)
    have hb := Nat.mul_le_mul_right (w^2) hn.le
    have hc := Nat.mul_le_mul h₃ (Nat.sub_le n (D+w))
    linarith only [ha,hb,hc,Nat.zero_le (n*w^2)]
  have h₅ : b*H≤128*n*w^2 := by
    have ha := Nat.mul_le_mul_left b (show H≤2*(H-1) by omega)
    linarith only [ha,hb,h₄]
  have h₆ := lmono (Nat.mul_pos hb' h₂) h₅
  rw [lmul hb' h₂,lmul (by positivity) (pow_pos hw' _),lpow,
    lmul (by decide) h₁,show L 128=7*L 2 by simpa using lpow 2 7] at h₆
  norm_num at h₆
  linarith only [h₆,hn',hw₁,h.hl,lpos h₀]

theorem exact (h : Big E X H D) (he : E=F+1) (hf : 0<F)
    (hx : X=K*F+1) (hd : H-1 ∣ D*X)
    (hv : D*(X*H+1)=(H+1)*n*E^2) : n=D := by
  by_contra hn
  obtain ⟨hn',w,hw,hw₀,hw'⟩ := offset h he hx hn hv
  obtain ⟨z,hz,hz'⟩ := second he hf hx hn' hv hw'
  obtain ⟨b,hb,hb'⟩ := third he hd hv hw' hw hw₀ hz' h.hh
  obtain ⟨h₀,h₁,h₂,h₃⟩ := sizes h he hn' hv hw' hw hw₀ hz' hz
  have h₄ := size_b h hn' hw hw₀ hb' hb h₀ h₁ h₂ h₃
  let M := max 100000000 (max D (max b z))
  have hm : 100000000≤M := le_max_left ..
  have hm₀ : 0<M := by omega
  have hm₁ : D≤M := by unfold M;omega
  have hm₂ : b≤M := by unfold M;omega
  have hm₃ : z≤M := by unfold M;omega
  have hm₄ : 10000*L M ≤ 86*L H := by
    rcases show M=100000000 ∨ M=D ∨ M=b ∨ M=z by unfold M;omega with him|him|him|him <;>
      rw [him]
    · have h₅ := lmono (by decide : 0<(100000000:ℕ)) (by decide : 100000000≤2^27)
      rw [lpow] at h₅
      norm_num at h₅
      linarith only [h₅,h.hl,lpos h.hh]
    · linarith only [h.hD,lpos h.hh]
    · exact h₄
    linarith only [h₂,lpos h.hh]
  have hm₅ : M^10≤w := by
    by_contra! he
    have h₅ := lmono hw he.le
    rw [lpow] at h₅
    norm_num at h₅
    linarith only [h₃,h₅,hm₄,lpos h.hh]
  exact exclude (M:=(M:ℤ)) (by omega) (by have := h.hd;omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hm₅)
      (relation hw₀ hz' h.hh hb')

#print axioms exact

end A211384Bridge.UpperRemainder
