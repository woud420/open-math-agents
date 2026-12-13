import A211384SixthInterlace

/-!
# Pairwise small overlap of sixth roots in a short interval

First divide out the entire sixth power of the common root divisor.
The relative width of the interval is unchanged. ABC forces the
remaining height to be large, bounding the divisor.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 1900000

variable {H X D A B c f J Z N G K u v : ℕ}

private theorem relative {a b s t : ℕ}
    (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (hh : 1<H) (h₀ : (heightThreshold (1/1000) : ℝ)+2*L 2 ≤ L H)
    (he : a*s^6 < b*t^6) (hw : H*(b*t^6) ≤ H*(a*s^6)+2*(b*t^6)) :
    3000*L H < 1003*L (b*t^6)+2500*L (a*b)+3000*L 2 := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le he.le
  have hy' : 0<y := by omega
  have hx := Nat.mul_pos ha (pow_pos hs 6)
  have hz := Nat.mul_pos hb (pow_pos ht 6)
  have h₁ : H*y ≤ 2*(b*t^6) := by
    linarith only [hw,congrArg (H*·) hy]
  have h₂ := lmono (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hh) hy') h₁
  rw [lmul (by omega) hy',lmul (by decide) hz] at h₂
  have h₃ := difference (η:=1/1000) (by norm_num) (by norm_num) hx hy' hy.symm
    (by linarith only [h₀,h₂,lpos (by decide : 1<(2:ℕ))])
  have h₄ := rad_mul ha (pow_pos hs 6)
  have h₅ := rad_mul hb (pow_pos ht 6)
  rw [rad_pow _ (by decide)] at h₄ h₅
  have h₆ := lmono hx he.le
  rw [lmul ha hb]
  rw [lmul ha (pow_pos hs 6),lpow] at h₆
  rw [lmul hb (pow_pos ht 6),lpow] at h₂ h₃ h₆ ⊢
  norm_num at h₂ h₃ h₆ ⊢
  linarith only [h₂,h₃,h₄,h₅,h₆,rad_le ha,rad_le hb,rad_le hs,rad_le ht]

theorem relative_gcd {a b s t : ℕ}
    (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (hh : 1<H) (h₀ : (heightThreshold (1/1000) : ℝ)+2*L 2 ≤ L H)
    (he : a*s^6 < b*t^6) (hw : H*(b*t^6) ≤ H*(a*s^6)+2*(b*t^6)) :
    3000*L H + 6018*L (s.gcd t) < 1003*L (b*t^6)+2500*L (a*b)+3000*L 2 := by
  let g := s.gcd t
  have hg := Nat.gcd_pos_of_pos_left t hs
  have h₁ : a*s^6 = g^6*(a*(s/g)^6) := by
    rw [mul_left_comm,←mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have h₂ : b*t^6 = g^6*(b*(t/g)^6) := by
    rw [mul_left_comm,←mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  have hs' : 0<s/g := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left ..)) hg
  have ht' : 0<t/g := Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right ..)) hg
  rw [h₁,h₂] at he hw
  have h₃ := Nat.lt_of_mul_lt_mul_left he
  have h₄ : H*(b*(t/g)^6) ≤ H*(a*(s/g)^6)+2*(b*(t/g)^6) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hg 6)
    linarith only [hw]
  have h₅ := relative ha hb hs' ht' hh h₀ h₃ h₄
  rw [h₂,lmul (pow_pos hg 6) (Nat.mul_pos hb (pow_pos ht' 6)),lpow]
  norm_num
  unfold g at *
  linarith only [h₅]

private theorem relative_bound {a b s t : ℕ}
    (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (hh : 1<H) (hl : 10000*L 2≤L H)
    (h₀ : (heightThreshold (1/1000) : ℝ)+2*L 2 ≤ L H)
    (he : a*s^6 < b*t^6) (hw : H*(b*t^6) ≤ H*(a*s^6)+2*(b*t^6))
    (hz : 1000*L (b*t^6) ≤ 3033*L H)
    (hab : 1000*L (a*b) ≤ 41*L H) : 40*L (s.gcd t) < L H := by
  have h := relative_gcd ha hb hs ht hh h₀ he hw
  linarith only [h,hz,hab,hl,lpos hh]

private theorem span {a b s t : ℕ}
    (p : Twisted H X D A B c f)
    (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (hd : 0<N) (hN : 100*L N≤L H+L 2)
    (hl : 10000*L 2≤L H) (hx : 332*L X < 1000*L H)
    (h₀ : (heightThreshold (1/1000) : ℝ)+2*L 2 ≤ L H)
    (he : a*s^6 < b*t^6) (hu : N*(B*f^6) ≤ a*s^6) (hv : b*t^6 ≤ N*(A*c^6))
    (hab : 1000*L (a*b) ≤ 41*L H) : 40*L (s.gcd t) < L H := by
  have hw : H*(b*t^6) ≤ H*(a*s^6)+2*(b*t^6) := by
    have h₁ : (H-1)*(A*c^6) ≤ (H+1)*(B*f^6) := by
      linarith only [p.slope,Nat.zero_le (H*D),
        congrArg (·*(A*c^6)) (Nat.sub_add_cancel p.hh.le)]
    linarith only [Nat.mul_le_mul_left N h₁,Nat.mul_le_mul_left (H+1) hu,
      Nat.mul_le_mul_left (H-1) hv,congrArg (·*(b*t^6)) (Nat.sub_add_cancel p.hh.le), he]
  have hz := lmono (Nat.mul_pos hb (pow_pos ht 6))
    (hv.trans (Nat.mul_le_mul_left N p.heights.2.1))
  rw [lmul hd (by have := p.hd; have := p.pos.1; positivity),
    lmul (by decide) (Nat.mul_pos p.hd (Nat.lt_trans Nat.zero_lt_one p.pos.1)),
    lmul p.hd (Nat.lt_trans Nat.zero_lt_one p.pos.1)] at hz
  exact relative_bound ha hb hs ht p.hh hl h₀ he hw
    (by linarith only [hz,hx,hl,hN,p.growth.2.2,lpos p.hh]) hab


theorem pairwise_roots (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hj : H<J) (hj' : J≤2*H) (hl : 10000*L 2≤L H)
    (h₀ : (heightThreshold (1/1000) : ℝ)+2*L 2 ≤ L H)
    (hx : 332*L X < 1000*L H) (hx' : 999*L H < 334*L X)
    (hz' : 999*L J < 334*L Z) (hd : (Nat.dist X Z)^10 ≤ H^19) :
    40*L (c.gcd u) < L H ∧ 40*L (c.gcd v) < L H ∧
      40*L (f.gcd u) < L H ∧ 40*L (f.gcd v) < L H := by
  obtain ⟨h₁,h₂,h₃⟩ := interlace p q hj hj' hl
    (by linarith only [h₀,lpos (by decide : 1<(2:ℕ))]) hx hx' hz' hd
  obtain ⟨_,ha,hb,hc,hf⟩ := p.pos
  obtain ⟨_,hg,hk,hu,hv⟩ := q.pos
  have hD := p.hd
  have hN := q.hd
  have h₄ := lmono (Nat.lt_trans Nat.zero_lt_one q.hh) hj'
  rw [lmul (by decide) (Nat.lt_trans Nat.zero_lt_one p.hh)] at h₄
  have h₅ : 100*L N≤L H+L 2 := by linarith only [q.growth.2.2,h₄]
  have h₆ := lmono (pow_pos (Nat.mul_pos ha hb) 100) p.hs
  have h₇ := lmono (pow_pos (Nat.mul_pos hg hk) 100) q.hs
  rw [lpow] at h₆ h₇
  norm_num at h₆ h₇
  have small (a b : ℕ) (ha' : 0<a) (hb' : 0<b) (ha₀ : a≤A*B) (hb₀ : b≤G*K) :
      1000*L (N*a*(D*b)) ≤ 41*L H := by
    rw [lmul (Nat.mul_pos hN ha') (Nat.mul_pos hD hb'),lmul hN ha',lmul hD hb']
    linarith only [lmono ha' ha₀,lmono hb' hb₀,h₄,h₅,h₆,h₇,hl,p.growth.2.2,lpos p.hh]
  have hA := Nat.le_mul_of_pos_right A hb
  have hB := Nat.le_mul_of_pos_left B ha
  have hG := Nat.le_mul_of_pos_right G hk
  have hK := Nat.le_mul_of_pos_left K hg
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.gcd_comm]
    apply span p (Nat.mul_pos hD hg) (Nat.mul_pos hN ha) hu hc hN h₅ hl hx h₀
    · rwa [mul_assoc D,mul_assoc N]
    · rw [mul_assoc D]
      exact (h₁.trans h₂).le
    · rw [mul_assoc N]
    rw [mul_comm (D*G)]
    exact small A G ha hg hA hG
  · rw [Nat.gcd_comm]
    apply span p (Nat.mul_pos hD hk) (Nat.mul_pos hN ha) hv hc hN h₅ hl hx h₀
    · rw [mul_assoc D,mul_assoc N]
      exact h₂.trans h₃
    · rw [mul_assoc D]
      exact h₁.le
    · rw [mul_assoc N]
    rw [mul_comm (D*K)]
    exact small A K ha hk hA hK
  · apply span p (Nat.mul_pos hN hb) (Nat.mul_pos hD hg) hf hu hN h₅ hl hx h₀
    · rw [mul_assoc N,mul_assoc D]
      exact h₁.trans h₂
    · rw [mul_assoc N]
    · rw [mul_assoc D]
      exact h₃.le
    exact small B G hb hg hB hG
  apply span p (Nat.mul_pos hN hb) (Nat.mul_pos hD hk) hf hv hN h₅ hl hx h₀
  · rwa [mul_assoc N,mul_assoc D]
  · rw [mul_assoc N]
  · rw [mul_assoc D]
    exact (h₂.trans h₃).le
  exact small B K hb hk hB hK

end A211384ABC.Twisted
