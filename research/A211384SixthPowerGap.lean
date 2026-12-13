import A211384SixthIndividual

/-!
# Simultaneous power gap for the terms and their multipliers

An individual split sixth power is large but has a small radical.
ABC applied after a direct subtraction makes the gap symmetric
in the order of the two terms.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 1800000
variable {H X D A B c f J Z N G K u v : ℕ}

private theorem sixth_gap {a b s t y : ℕ}
    (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t) (hy : 0<y)
    (he : a*s^6+y=b*t^6)
    (h₀ : (heightThreshold (1/1000) : ℝ) ≤ L (b*t^6) - L y) :
    1997*L (b*t^6) < 2500*L (a*b) + 3000*L y := by
  have h := difference (by norm_num) (by norm_num)
    (Nat.mul_pos ha (pow_pos hs _)) hy he h₀
  have h₁ := rad_mul ha (pow_pos hs 6)
  have h₂ := rad_mul hb (pow_pos ht 6)
  rw [rad_pow _ (by decide)] at h₁ h₂
  have h₃ := lmono (Nat.mul_pos ha (pow_pos hs 6))
    (show a*s^6≤b*t^6 by omega)
  rw [lmul ha (pow_pos hs 6),lpow,lmul hb (pow_pos ht 6),lpow] at h₃
  rw [lmul hb (pow_pos ht 6),lpow] at h
  rw [lmul ha hb,lmul hb (pow_pos ht 6),lpow]
  norm_num at h₃ h ⊢
  linarith only [h,h₁,h₂,h₃,rad_le ha,rad_le hb,rad_le hs,rad_le ht]

private theorem upper_log {d y : ℕ}
    (hh : 1<H) (hj : H<J) (hx : 0<X) (hd : 0<D) (hn : 0<N)
    (hy : 0<y) (h : H*J*y ≤ 4*D*N*(d*H*J+X*(J-H))) :
    L y ≤ 3*L 2 + L D + L N + max (L d) (L X+L (J-H)-L H-L J) := by
  have hp := Nat.lt_trans Nat.zero_lt_one hh
  have hq : 0<J := by omega
  have ht := Nat.sub_pos_of_lt hj
  have h₀ : L 8 = 3*L 2 := by simpa using lpow 2 3
  rcases le_total (d*H*J) (X*(J-H)) with he|he
  · have h₁ : H*J*y ≤ 8*D*N*(X*(J-H)) := by
      linarith only [h,Nat.mul_le_mul_left (4*D*N) he]
    have h₂ := lmono (by positivity) h₁
    rw [lmul (Nat.mul_pos hp hq) hy,lmul hp hq,lmul (by positivity) (Nat.mul_pos hx ht),
      lmul (by positivity) hn,lmul (by decide) hd,lmul hx ht,h₀] at h₂
    linarith only [h₂,le_max_right (L d) (L X+L (J-H)-L H-L J)]
  have h₁ : y ≤ 8*D*N*d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hq)
    linarith only [h,Nat.mul_le_mul_left (4*D*N) he]
  have hd' : 0<d := Nat.pos_of_mul_pos_left (hy.trans_le h₁)
  have h₂ := lmono hy h₁
  rw [lmul (by positivity) hd',lmul (by positivity) hn,lmul (by decide) hd,h₀] at h₂
  linarith only [h₂,le_max_left (L d) (L X+L (J-H)-L H-L J)]

theorem individual_gap (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hj : H<J) (h₀ : (heightThreshold (1/1000) : ℝ) ≤ L H) :
    let M := max (L (Nat.dist X Z)) (L X+L (J-H)-L H-L J)
    L X ≤ L H + 4*L 2 + M ∨
      1997*L X < 3000*M + 2500*(L (A*B)+L (G*K)) + 3503*(L D+L N) + 10997*L 2 := by
  dsimp only
  obtain ⟨a,b,s,t,y,ha,hb,hs,ht,hy,hab,he,hx,hw⟩ := individual p q hj
  obtain ⟨hx₀,hA,hB,_,_⟩ := p.pos
  obtain ⟨_,hG,hK,_,_⟩ := q.pos
  have hx' := Nat.lt_trans Nat.zero_lt_one hx₀
  have hd := p.hd
  have hn := q.hd
  have h₁ := upper_log p.hh hj hx' hd hn hy hw
  have h₂ := lmono (by positivity) hx
  rw [lmul (Nat.mul_pos hd hn) hx',lmul hd hn,
    lmul (by decide) (Nat.mul_pos hb (pow_pos ht 6))] at h₂
  by_cases h : (heightThreshold (1/1000) : ℝ) ≤ L (b*t^6) - L y
  · right
    have h₃ := lmono (by positivity) hab
    rw [lmul (by positivity) hn,lmul (by positivity) hd,
      lmul (Nat.mul_pos hA hB) (Nat.mul_pos hG hK)] at h₃
    linarith only [h₁,h₂,h₃,sixth_gap ha hb hs ht hy he h]
  left
  push Not at h
  linarith only [h,h₀,h₁,h₂]

theorem power_gap (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hj : H<J) (hl : 10000*L 2≤L H)
    (h₀ : (heightThreshold (1/1000) : ℝ) ≤ L H)
    (hx : 332*L X < 1000*L H) (hx' : 999*L H < 334*L X) :
    H^19 < (J-H)^20 ∨ H^39 < (Nat.dist X Z)^20 := by
  by_contra! h
  obtain ⟨ht,hd⟩ := h
  have hp := Nat.lt_trans Nat.zero_lt_one p.hh
  have h₁ := lmono (pow_pos (Nat.sub_pos_of_lt hj) 20) ht
  have h₂ : 20*L (Nat.dist X Z) ≤ 39*L H := by
    by_cases hz : Nat.dist X Z=0
    · rw [hz,show L 0=0 by simp [L]]
      linarith only [lpos p.hh]
    have h₂ := lmono (pow_pos (Nat.pos_of_ne_zero hz) 20) hd
    rw [lpow,lpow] at h₂
    norm_num at h₂
    exact h₂
  have h₃ : J≤2*H := by
    have h₃ := (Nat.pow_le_pow_iff_left (by decide : 20≠0)).mp
      (ht.trans (Nat.pow_le_pow_right hp (by decide : 19≤20)))
    omega
  have h₄ := lmono (hp.trans hj) h₃
  rw [lmul (by decide) hp] at h₄
  obtain ⟨_,ha,hb,_,_⟩ := p.pos
  obtain ⟨_,hg,hk,_,_⟩ := q.pos
  have h₅ := lmono (pow_pos (Nat.mul_pos ha hb) 100) p.hs
  have h₆ := lmono (pow_pos (Nat.mul_pos hg hk) 100) q.hs
  simp only [lpow] at h₁ h₅ h₆
  norm_num at h₁ h₅ h₆
  have h₇ := p.individual_gap q hj h₀
  dsimp only at h₇
  have h₈ := lmono hp hj.le
  rcases max_choice (L (Nat.dist X Z)) (L X+L (J-H)-L H-L J) with he|he <;>
    rw [he] at h₇ <;> rcases h₇ with h₇|h₇ <;>
    linarith only [hx,hx',hl,h₁,h₂,h₄,h₅,h₆,h₇,h₈,lpos p.hh,p.growth.2.2,q.growth.2.2]

end A211384ABC.Twisted
