import A211384BridgePrimeHalf

/-!
# A cubic divisor of the upper sixth power

Write E for an earlier value whose predecessor E−1 divides X−1.
If E is large and E³ divides the upper sixth power with its twist B,
the cofactor must equal the original denominator D. Reduction modulo
H and H−1 gives incompatible constants for every other cofactor.
-/

namespace A211384Bridge
open A211384ABC
set_option maxHeartbeats 2200000

namespace UpperCube
variable {H X E D A B c f n b m : ℕ}

theorem endpoints (h : Twisted H X D A B c f) (he : B*f^6=n*E^3) :
    n*E^3 ≡ D [MOD H] ∧ 2*(n*E^3) ≡ D [MOD H-1] := by
  have h₀ := h.hv
  rw [he] at h₀
  have h₁ : H ≡ 0 [MOD H] := Nat.modulus_modEq_zero
  have h₂ : H ≡ 1 [MOD H-1] := by
    rw [←Nat.sub_add_cancel (show 1≤H from h.hh.le)] at *
    simp
  have h₃ : D*X ≡ 0 [MOD H-1] := by
    have h₄ := ((h₂.mul_left (X-1)).add_right 1).mul_left D
    rw [h.hu,mul_one,Nat.sub_add_cancel h.pos.1.le] at h₄
    exact h₄.symm.trans (dvd_mul_right ..).modEq_zero_nat
  constructor
  · have h₄ := ((h₁.mul_left X).add_right 1).mul_left D
    rw [h₀,mul_zero,zero_add,mul_one] at h₄
    simpa using (((h₁.add_right 1).mul_right (n*E^3)).symm.trans h₄)
  have h₄ := ((h₂.mul_left X).add_right 1).mul_left D
  rw [h₀,mul_one,mul_add D,mul_one] at h₄
  simpa using (((h₂.add_right 1).mul_right (n*E^3)).symm.trans (h₄.trans (h₃.add_right D)))

private theorem difference (h : Twisted H X D A B c f) (he : B*f^6=n*E^3)
    (hd : E-1 ∣ X-1) (hE : 1<E) (hn : n≠D) :
    ∃ b m : ℕ, 0<b ∧ b ≤ max n D ∧ 0 < m ∧ m*(E-1)=b*(H+1) := by
  have h₀ : E ≡ 1 [MOD E-1] := by
    exact (Nat.modEq_iff_dvd' hE.le).mpr dvd_rfl |>.symm
  have h₁ : X ≡ 1 [MOD E-1] :=
    (Nat.modEq_iff_dvd' h.pos.1.le).mpr hd |>.symm
  have h₂ := ((h₁.mul_right H).add_right 1).mul_left D
  rw [h.hv,he,one_mul] at h₂
  have h₃ := (((h₀.pow 3).mul_left n).mul_left (H+1)).symm.trans h₂
  rw [one_pow,mul_one,mul_comm (H+1)] at h₃
  rcases hn.lt_or_gt with h₄|h₄
  · have h₅ := h₃.dvd'
    rw [←Nat.sub_mul] at h₅
    obtain ⟨m,hm⟩ := h₅
    refine ⟨D-n,m,by omega,by omega,?_,by rw [hm,mul_comm]⟩
    apply Nat.pos_of_mul_pos_left (a:=E-1)
    rw [←hm]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h₅ := h₃.symm.dvd'
  rw [←Nat.sub_mul] at h₅
  obtain ⟨m,hm⟩ := h₅
  refine ⟨n-D,m,by omega,by omega,?_,by rw [hm,mul_comm]⟩
  apply Nat.pos_of_mul_pos_left (a:=E-1)
  rw [←hm]
  exact Nat.mul_pos (by omega) (Nat.succ_pos _)

private theorem incompatible (h : Twisted H X D A B c f) (he : B*f^6=n*E^3)
    (hE : 1<E) (hn : 0<n) (hb : 0<b) (hm : m*(E-1)=b*(H+1))
    (hsmall : D*m^3<H-1) (hsmall' : 2*(n*(2*b+m)^3)<H-1) : False := by
  obtain ⟨h₁,h₂⟩ := endpoints h he
  have h₃ : m*E=b*(H+1)+m := by
    rw [←hm,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hE.le]
  have h₄ : H ≡ 0 [MOD H] := Nat.modulus_modEq_zero
  have h₅ : H ≡ 1 [MOD H-1] := ((Nat.modEq_iff_dvd' h.hh.le).mpr dvd_rfl).symm
  have h₆ : m*E ≡ b+m [MOD H] := by
    rw [h₃]
    simpa using (((h₄.add_right 1).mul_left b).add_right m)
  have h₇ : m*E ≡ 2*b+m [MOD H-1] := by
    rw [h₃,mul_comm 2]
    simpa using (((h₅.add_right 1).mul_left b).add_right m)
  have h₈ := h₁.mul_right (m^3)
  rw [show n*E^3*m^3=n*(m*E)^3 by ring] at h₈
  have h₉ := h₂.mul_right (m^3)
  rw [show 2*(n*E^3)*m^3=2*(n*(m*E)^3) by ring] at h₉
  have ha : n*(b+m)^3 < 2*(n*(2*b+m)^3) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (show b+m≤2*b+m by omega) 3))
      (by have : 0<n*(2*b+m)^3 := by positivity
          omega)
  exact ha.ne ((((h₆.pow 3).mul_left n).symm.trans h₈).eq_of_lt_of_lt
    (by omega) (by omega) |>.trans
    (((((h₇.pow 3).mul_left n).mul_left 2).symm.trans h₉).eq_of_lt_of_lt hsmall' hsmall).symm)

theorem log_max {u v : ℕ} {x : ℝ} (hu : L u ≤ x) (hv : L v ≤ x) :
    L (max u v) ≤ x := by
  rcases le_total u v with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

theorem log_four : L 4 = 2*L 2 := by simpa using lpow 2 2

theorem log_small {w : ℕ} (h : 1<H) (hw : 0<w) (hl : 100000*L 2≤L H)
    (hw' : 2*L w≤L H) : w<H-1 := by
  by_contra! h₁
  have h₂ := lmono (show 0<H by omega) (show H≤2*w by omega)
  rw [lmul (by decide) hw] at h₂
  linarith only [h₂,hw',hl,lpos h]

theorem fixed (h : Twisted H X D A B c f) (he : B*f^6=n*E^3)
    (hd : E-1 ∣ X-1) (hE : 1<E) (hx : 999*L H < 334*L X)
    (hy : 332*L X < 1000*L H) (hl : 100000*L 2≤L H) (ht : X^33 < E^100) :
    n=D := by
  have hX := h.pos.1
  have hH := h.hh
  have hD := h.hd
  have hB := h.pos.2.2.1
  have hf := h.pos.2.2.2.2
  have hn := Nat.pos_of_mul_pos_right (show 0<n*E^3 by rw [←he];positivity)
  have h₀ := lmono (pow_pos (show 0<X by omega) 33) ht.le
  have h₁ := lmono (pow_pos hD 100) h.ht
  have h₂ := lmono (Nat.mul_pos hn (pow_pos (show 0<E by omega) 3))
    (show n*E^3 ≤ 2*(D*X) by rw [←he];exact h.heights.2.2.2)
  rw [lmul hn (by positivity), lpow,lmul (by decide) (by positivity),lmul hD (by omega)] at h₂
  rw [lpow,lpow] at h₀
  rw [lpow] at h₁
  norm_num at h₀ h₁ h₂
  have h₃ : L n≤L H/20 := by linarith only [h₀,h₁,h₂,hy,hl,lpos hH]
  have h₄ : L D≤L H/20 := by linarith only [h₁,lpos hH]
  by_contra hne
  obtain ⟨b,m,hb,hb',hm,hm'⟩ := difference h he hd hE hne
  have h₅ := (lmono hb hb').trans (log_max h₃ h₄)
  have h₆ : m*E≤4*(b*H) := by
    have h₇ : m*E≤2*(m*(E-1)) := by
      linarith only [Nat.mul_le_mul_left m (show E≤2*(E-1) by omega)]
    rw [hm'] at h₇
    linarith only [h₇,Nat.mul_le_mul_left b (show H+1≤2*H by omega)]
  have h₇ := lmono (Nat.mul_pos hm (show 0<E by omega)) h₆
  rw [lmul hm (by omega),lmul (by decide) (by positivity),log_four,lmul hb (by omega)] at h₇
  have h₈ : L m≤L H/10 := by linarith only [h₇,h₅,hx,h₀,hl,lpos hH]
  have h₉ : L (2*b+m)≤2*L 2+L H/10 := by
    have h₉ := lmono (show 0<2*b+m by omega) (show 2*b+m≤4*max b m by omega)
    rw [lmul (by decide) (by omega),log_four] at h₉
    exact h₉.trans (add_le_add_right (log_max (by linarith only [h₅,lpos hH]) h₈) _)
  apply incompatible h he hE hn hb hm'
  · apply log_small hH (by positivity) hl
    rw [lmul hD (by positivity),lpow]
    norm_num
    linarith only [h₄,h₈,lpos hH]
  apply log_small hH (by positivity) hl
  rw [lmul (by decide) (by positivity),lmul hn (by positivity),lpow]
  norm_num
  linarith only [h₃,h₉,hl,lpos hH]

#print axioms fixed

end UpperCube
end A211384Bridge
