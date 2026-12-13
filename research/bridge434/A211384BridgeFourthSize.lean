import A211384BridgeFourthCarry
import A211384BridgeNonexactHalf

/-!
# Height comparison for the fourth-power remainder
-/

namespace A211384Bridge.Fourth
open A211384ABC
set_option maxHeartbeats 2200000

variable {X H u n D w t z k J : ℕ}

structure Big (u X H D n : ℕ) : Prop where
  hh : 1<H
  hx : 0<X
  hd : 0<D
  hu : 1<u
  hn : 0<n
  hl : 100000*L 2≤L H
  hX : 100000*L X≤300001*L H
  hD : 100000*L D≤L H
  hE : 833*L H≤1000*L u
  hv : D*(X*H+1)=(H+1)*n*u^3

theorem small (h : Big u X H D n) :
    n<D*u ∧ D<n*u ∧ 10000*L n≤5011*L H := by
  have h₀ := h.hh
  have h₁ := h.hx
  have h₂ := h.hd
  have h₃ := h.hu
  have h₄ := h.hn
  have h₅ : 0<H := by omega
  have h₆ : 0<u := by omega
  have h₇ : n*u^3≤D*X := by
    apply Nat.le_of_mul_le_mul_left _ (show H+1>0 by omega)
    rw [←mul_assoc,←h.hv,mul_comm (H+1),mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [mul_add,mul_one];omega)
  have h₈ := lmono (Nat.mul_pos h₄ (pow_pos h₆ _)) h₇
  rw [lmul h₄ (pow_pos h₆ _),lpow,lmul h₂ h₁] at h₈
  norm_num at h₈
  have h₉ : 10000*L n≤5011*L H := by
    linarith only [h₈,h.hD,h.hE,h.hX,lpos h₀]
  refine ⟨?_,?_,h₉⟩
  · by_contra! hn
    have h₁₀ := lmono h₆ ((Nat.le_mul_of_pos_left u h₂).trans hn)
    linarith only [h₁₀,h₉,h.hE,lpos h₀]
  by_contra! hd
  have h₁₀ := lmono h₆ ((Nat.le_mul_of_pos_left u h₄).trans hd)
  linarith only [h₁₀,h.hD,h.hE,lpos h₀]

theorem heights (h : Big u X H D n)
    (h₁ : w*u+t=(H+1)*D) (h₂ : t*u+w=(H+1)*n)
    (hw : 0<w) (ht : 0<t) :
    10000*L w≤1671*L H ∧ 10000*L t≤6682*L H ∧
      10000*L n≤5011*L H ∧ 999*L H≤1000*(L w+L u) := by
  have h₀ := h.hh
  have h₃ := h.hd
  have h₄ := h.hn
  have h₅ : 0<H := by omega
  have h₆ : 0<u := Nat.zero_lt_one.trans h.hu
  have h₇ := lmono (Nat.mul_pos hw h₆)
    ((show w*u≤(H+1)*D by omega).trans (Nat.mul_le_mul_right _ (show H+1≤2*H by omega)))
  have h₈ := lmono (Nat.mul_pos ht h₆)
    ((show t*u≤(H+1)*n by omega).trans (Nat.mul_le_mul_right _ (show H+1≤2*H by omega)))
  rw [lmul hw h₆,lmul (by positivity) h₃,lmul (by decide) h₅] at h₇
  rw [lmul ht h₆,lmul (by positivity) h₄,lmul (by decide) h₅] at h₈
  have h₉ := (small h).2.2
  have h₁₀ : 10000*L t≤6682*L H := by
    linarith only [h₈,h.hE,h₉,h.hl,lpos h₀]
  have h₁₁ : 2*t<H := by
    by_contra! ha
    have h₁₂ := lmono h₅ ha
    rw [lmul (by decide) ht] at h₁₂
    linarith only [h₁₂,h₁₀,h.hl,lpos h₀]
  have h₁₂ := Nat.le_mul_of_pos_right (H+1) h₃
  have h₁₃ := lmono h₅ (show H≤2*(w*u) by omega)
  rw [lmul (by decide) (by positivity),lmul hw h₆] at h₁₃
  exact ⟨by linarith only [h₇,h.hE,h.hD,h.hl,lpos h₀],h₁₀,h₉,
    by linarith only [h₁₃,h.hl,lpos h₀]⟩


theorem lower (h : Big u X H D n)
    (h₁ : w*u+t=(H+1)*D) (h₂ : t*u+w=(H+1)*n)
    {K : ℕ} (h₃ : D*K*H=(H+1)*n*u+t)
    (hw : 0<w) (ht : 0<t) :
    49*L H≤100*L n := by
  obtain ⟨h₄,h₅,_,_⟩ := heights h h₁ h₂ hw ht
  let Q : ℤ := ((n:ℤ)-w)^2+D*t
  have hd := h.hd
  have hn := h.hn
  have h₆ : (H:ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    have h₀ := congrArg (fun x : ℕ => (x:ZMod H)) h₃
    have h₇ := congrArg (fun x : ℕ => (x:ZMod H)) h₂
    have h₈ := congrArg (fun x : ℕ => (x:ZMod H)) h₁
    unfold Q
    push_cast at *
    simp only [ZMod.natCast_self,mul_zero,zero_add,one_mul] at h₀ h₇ h₈
    linear_combination -(↑n-↑w)*h₇ - (↑t)*h₈ - (↑t)*h₀
  have h₇ : H≤n^2+w^2+D*t := by
    have h₈ := Int.le_of_dvd (show 0<Q by unfold Q;positivity) h₆
    zify
    unfold Q at h₈
    linarith only [h₈,show 0<(n:ℤ)*w by positivity]
  by_contra! ha
  have h₈ : 4*n^2<H := by
    by_contra! he
    have h₉ := lmono (Nat.zero_lt_one.trans h.hh) he
    rw [lmul (by decide) (by positivity),lpow,show L 4=2*L 2 by simpa using lpow 2 2] at h₉
    norm_num at h₉
    linarith only [h₉,ha,h.hl,lpos h.hh]
  have h₉ : 4*w^2<H := by
    by_contra! he
    have ha := lmono (Nat.zero_lt_one.trans h.hh) he
    rw [lmul (by decide) (by positivity),lpow,show L 4=2*L 2 by simpa using lpow 2 2] at ha
    norm_num at ha
    linarith only [ha,h₄,h.hl,lpos h.hh]
  have h₁₀ : 4*(D*t)<H := by
    by_contra! he
    have ha := lmono (Nat.zero_lt_one.trans h.hh) he
    rw [lmul (by decide) (by positivity),lmul hd ht,show L 4=2*L 2 by simpa using lpow 2 2] at ha
    linarith only [ha,h.hD,h₅,h.hl,lpos h.hh]
  omega

theorem narrow (h : Big u X H D n)
    (h₁ : w*u+t=(H+1)*D) (h₂ : t*u+w=(H+1)*n)
    {K : ℕ} (h₃ : D*K*H=(H+1)*n*u+t)
    (hw : 0<w) (ht : 0<t) :
    4*w≤n ∧ 4*D^2≤n ∧ D<n ∧ 15*L H≤100*L w := by
  have hd := h.hd
  have hn := h.hn
  have hu := Nat.zero_lt_one.trans h.hu
  obtain ⟨h₄,_,_,h₅⟩ := heights h h₁ h₂ hw ht
  have h₆ := lower h h₁ h₂ h₃ hw ht
  have h₇ : 4*D^2≤n := by
    by_contra! he
    have ha := lmono hn he.le
    rw [lmul (by decide) (by positivity),lpow,show L 4=2*L 2 by simpa using lpow 2 2] at ha
    norm_num at ha
    linarith only [ha,h.hD,h₆,h.hl,lpos h.hh]
  have h₈ : D<n := by have := Nat.le_self_pow (by decide : 2≠0) D;omega
  refine ⟨?_,h₇,h₈,?_⟩
  · by_contra! he
    have ha := lmono hn he.le
    rw [lmul (by decide) hw,show L 4=2*L 2 by simpa using lpow 2 2] at ha
    linarith only [ha,h₄,h₆,h.hl,lpos h.hh]
  have h₉ : n*u^3≤D*X := by
    apply Nat.le_of_mul_le_mul_left _ (show H+1>0 by omega)
    rw [←mul_assoc,←h.hv,mul_comm (H+1),mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := h.hx;rw [mul_add,mul_one];omega)
  have ha := lmono (Nat.mul_pos hn (pow_pos hu 3)) h₉
  rw [lmul hn (pow_pos hu _),lpow,lmul hd h.hx] at ha
  norm_num at ha
  linarith only [ha,h₆,h₅,h.hD,h.hX,lpos h.hh]

end A211384Bridge.Fourth
