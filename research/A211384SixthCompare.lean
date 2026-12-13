import A211384ABCDifference

/-!
# Comparing different sixth-power twists

A point records the two sixth powers after clearing the denominators
H−1 and H+1. Both the height and the radical estimates are uniform
in the twists.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2300000

structure Twisted (H X D A B c f : ℕ) : Prop where
  hh : 1<H
  hx : H^100 ≤ X^35
  hy : X^32 ≤ H^100
  hd : 0<D
  ht : D^100 ≤ H
  hs : (A*B)^100 ≤ H
  hu : D*((X-1)*H+1)=(H-1)*(A*c^6)
  hv : D*(X*H+1)=(H+1)*(B*f^6)

namespace Twisted
variable {H X D A B c f : ℕ}

private theorem pow_bound {X D : ℕ} (h : X^100 ≤ D^35) (hx : 1<X) : 1<D := by
  by_contra! hn
  have ht := h.trans (Nat.pow_le_pow_left hn _)
  exact (one_lt_pow₀ hx (by decide : 100≠0)).not_ge (by simpa using ht)

theorem pos (p : Twisted H X D A B c f) :
    1<X ∧ 0<A ∧ 0<B ∧ 0<c ∧ 0<f := by
  have h₁ : 0<(H-1)*(A*c^6) := by rw [←p.hu]; exact Nat.mul_pos p.hd (Nat.succ_pos _)
  have h₂ : 0<(H+1)*(B*f^6) := by rw [←p.hv]; exact Nat.mul_pos p.hd (Nat.succ_pos _)
  have h₃ := Nat.pos_of_mul_pos_left h₁
  have h₄ := Nat.pos_of_mul_pos_left h₂
  exact ⟨pow_bound p.hx p.hh,Nat.pos_of_mul_pos_right h₃,Nat.pos_of_mul_pos_right h₄,
    Nat.pos_of_ne_zero fun h => by simp [h] at h₃,
    Nat.pos_of_ne_zero fun h => by simp [h] at h₄⟩

theorem heights (p : Twisted H X D A B c f) :
    D*X ≤ 2*(A*c^6) ∧ A*c^6 ≤ 2*(D*X) ∧
    D*X ≤ 2*(B*f^6) ∧ B*f^6 ≤ 2*(D*X) := by
  have hh := p.hh
  have hx := p.pos.1
  have h₀ : X-1+1=X := by omega
  have h₁ : (X-1)*H+1 ≤ X*H := by nlinarith only [h₀,hh]
  have h₂ : X*H ≤ 2*((X-1)*H+1) := by
    nlinarith only [Nat.mul_le_mul_right H (show X≤2*(X-1) by omega)]
  have h₃ : X*H+1 ≤ 2*(X*H) := by nlinarith only [Nat.mul_pos (by omega : 0<X) (by omega : 0<H)]
  have h₄ : H≤2*(H-1) := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<H)
    nlinarith only [p.hu,Nat.mul_le_mul_left D h₂,
      Nat.mul_le_mul_right (A*c^6) (Nat.sub_le H 1)]
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<H)
    nlinarith only [p.hu,Nat.mul_le_mul_left D h₁,Nat.mul_le_mul_right (A*c^6) h₄]
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<H)
    nlinarith only [p.hv,Nat.zero_le D,Nat.mul_le_mul_right (B*f^6) (show H+1≤2*H by omega)]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<H)
  nlinarith only [p.hv,Nat.mul_le_mul_left D h₃,Nat.zero_le (B*f^6)]

theorem rad_height (p : Twisted H X D A B c f) :
    600*(L (radical (A*c^6))+L (radical (B*f^6))) ≤
      200*L X+200*L 2+7*L H := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  have hx' := Nat.lt_trans Nat.zero_lt_one hx
  have h₁ := rad_mul ha (pow_pos hc 6)
  have h₂ := rad_mul hb (pow_pos hf 6)
  rw [rad_pow c (by decide)] at h₁
  rw [rad_pow f (by decide)] at h₂
  have h₃ := lmono (Nat.mul_pos ha (pow_pos hc 6)) p.heights.2.1
  have h₄ := lmono (Nat.mul_pos hb (pow_pos hf 6)) p.heights.2.2.2
  rw [lmul ha (pow_pos hc 6),lpow,lmul (by decide) (Nat.mul_pos p.hd hx'),
    lmul p.hd hx'] at h₃
  rw [lmul hb (pow_pos hf 6),lpow,lmul (by decide) (Nat.mul_pos p.hd hx'),
    lmul p.hd hx'] at h₄
  have h₅ := lmono (pow_pos p.hd 100) p.ht
  have h₆ := lmono (pow_pos (Nat.mul_pos ha hb) 100) p.hs
  rw [lpow] at h₅
  rw [lpow,lmul ha hb] at h₆
  norm_num at h₃ h₄ h₅ h₆
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,rad_le ha,rad_le hb,rad_le hc,rad_le hf]

variable {J Z N G K u v : ℕ}

private theorem abc_gap {E W Y T R : ℕ} {S M : ℝ}
    (he : 0<E) (hw : 0<W) (ht : 0<T) (hr : 0<R)
    (hs : L (radical E)+L (radical W)+L (radical T)+L (radical R) ≤ S)
    (h : M ≤ L W+L T)
    (hy : 0<Y) (hd : E*R+Y=W*T)
    (h₀ : (heightThreshold (1/1000) : ℝ) ≤ M-L Y) :
    999*M < 1000*(S+L Y) := by
  have hl := lmul hw ht
  have hb := difference (by norm_num : (0:ℝ)<1/1000) (by norm_num)
    (Nat.mul_pos he hr) hy hd (by linarith only [h₀,h,hl])
  linarith only [hb,hl,h,hs,rad_mul he hr,rad_mul hw ht]

private theorem lower_log (p : Twisted H X D A B c f) :
    L X ≤ L (A*c^6)+L 2 ∧ L X ≤ L (B*f^6)+L 2 := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  have hx' := Nat.lt_trans Nat.zero_lt_one hx
  have h₁ := lmono hx' ((Nat.le_mul_of_pos_left X p.hd).trans p.heights.1)
  have h₂ := lmono hx' ((Nat.le_mul_of_pos_left X p.hd).trans p.heights.2.2.1)
  rw [lmul (by decide) (Nat.mul_pos ha (pow_pos hc 6)),add_comm] at h₁
  rw [lmul (by decide) (Nat.mul_pos hb (pow_pos hf 6)),add_comm] at h₂
  exact ⟨h₁,h₂⟩

private theorem scales (p : Twisted H X D A B c f) :
    100*L H ≤ 35*L X ∧ 32*L X ≤ 100*L H ∧ 100*L D ≤ L H := by
  have h₁ := lmono (pow_pos (Nat.lt_trans Nat.zero_lt_one p.hh) 100) p.hx
  have h₂ := lmono (pow_pos (Nat.lt_trans Nat.zero_lt_one p.pos.1) 32) p.hy
  have h₃ := lmono (pow_pos p.hd 100) p.ht
  rw [lpow,lpow] at h₁ h₂
  rw [lpow] at h₃
  norm_num at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem split_gap {Y : ℕ} (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hy : 0<Y) (hd : A*c^6*(K*v^6)+Y=B*f^6*(G*u^6))
    (hl : 1000*L 2 ≤ L X+L Z)
    (ht : 4*(heightThreshold (1/1000) : ℝ) ≤ L X+L Z) :
    65*(L X+L Z) < 100*L Y := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  obtain ⟨hz,hg,hk,hu,hv⟩ := q.pos
  have h₁ := p.scales.1
  have h₂ := q.scales.1
  have h₃ : L (radical (A*c^6))+L (radical (B*f^6))+
      L (radical (G*u^6))+L (radical (K*v^6)) ≤ 34/100*(L X+L Z) := by
    linarith only [p.rad_height,q.rad_height,h₁,h₂,hl,lpos (by decide : 1<(2:ℕ))]
  have h₄ : L X+L Z-2*L 2 ≤ L (B*f^6)+L (G*u^6) := by
    linarith only [p.lower_log.2,q.lower_log.1]
  by_contra! h
  have h₅ : (heightThreshold (1/1000) : ℝ) ≤ L X+L Z-2*L 2-L Y := by
    linarith only [h,ht,hl,lpos (by decide : 1<(2:ℕ))]
  have h₆ := abc_gap (Nat.mul_pos ha (pow_pos hc 6)) (Nat.mul_pos hb (pow_pos hf 6))
    (Nat.mul_pos hg (pow_pos hu 6)) (Nat.mul_pos hk (pow_pos hv 6)) h₃ h₄ hy hd h₅
  linarith only [h,h₆,hl,lpos (by decide : 1<(2:ℕ))]

private theorem fixed_identity (p : Twisted H X D A B c f)
    (q : Twisted H Z N G K u v) :
    (H-1)*(H+1)*(A*c^6*(K*v^6)) + D*N*H^2*Z =
      (H-1)*(H+1)*(B*f^6*(G*u^6)) + D*N*H^2*X := by
  have h₁ : ((X-1)*H+1)*((Z*H)+1)+H^2*Z =
      (X*H+1)*((Z-1)*H+1)+H^2*X := by
    have hx := p.pos.1
    have hz := q.pos.1
    have hx' := Nat.sub_add_cancel (by omega : 1≤X)
    have hz' := Nat.sub_add_cancel (by omega : 1≤Z)
    nlinarith only [congrArg (fun n => n*H*(Z*H+1)) hx',
      congrArg (fun n => n*H*(X*H+1)) hz']
  have h₂ := congrArg (fun n => D*N*n) h₁
  have h₃ := congrArg₂ (·*·) p.hu q.hv
  have h₄ := congrArg₂ (·*·) p.hv q.hu
  nlinarith only [h₂,h₃,h₄]

private theorem fixed_error (p : Twisted H X D A B c f)
    (q : Twisted H Z N G K u v) (hx : X<Z) :
    ∃ Y, 0<Y ∧ A*c^6*(K*v^6)+Y=B*f^6*(G*u^6) ∧ Y ≤ 2*D*N*Z := by
  have hh := p.hh
  have h₀ : 0<D*N*H^2 := Nat.mul_pos (Nat.mul_pos p.hd q.hd) (pow_pos (by omega) 2)
  have h₁ := p.fixed_identity q
  have h₂ := Nat.mul_lt_mul_of_pos_left hx h₀
  have h₃ : A*c^6*(K*v^6)<B*f^6*(G*u^6) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(H-1)*(H+1))
    omega
  obtain ⟨Y,hY⟩ := Nat.exists_eq_add_of_le h₃.le
  refine ⟨Y,by omega,hY.symm,?_⟩
  rw [hY,mul_add] at h₁
  have h₄ : H^2 ≤ 2*((H-1)*(H+1)) := by
    nlinarith only [Nat.mul_le_mul_right H (show H≤2*(H-1) by omega),Nat.zero_le (H-1)]
  apply Nat.le_of_mul_le_mul_left _ (show 0<(H-1)*(H+1) by
    exact Nat.mul_pos (by omega) (by omega))
  nlinarith only [h₁,Nat.mul_le_mul_right (D*N*Z) h₄,Nat.zero_le (D*N*H^2*X)]

private theorem fixed_le (p : Twisted H X D A B c f)
    (q : Twisted H Z N G K u v)
    (hl : 200*L 2 ≤ L H) (ht : (heightThreshold (1/1000) : ℝ) ≤ L H) : Z ≤ X := by
  by_contra! hx
  obtain ⟨Y,hy,he,hy'⟩ := p.fixed_error q hx
  have h₀ := lmono hy hy'
  rw [lmul (Nat.mul_pos (Nat.mul_pos (by decide) p.hd) q.hd)
    (Nat.lt_trans Nat.zero_lt_one q.pos.1),lmul (Nat.mul_pos (by decide) p.hd) q.hd,
    lmul (by decide) p.hd] at h₀
  obtain ⟨h₁,_,h₂⟩ := p.scales
  obtain ⟨h₃,h₄,h₅⟩ := q.scales
  have h₆ := lpos (by decide : 1<(2:ℕ))
  have h₇ := split_gap p q hy he (by linarith only [h₁,h₃,hl,h₆])
    (by linarith only [h₁,h₃,ht,lpos p.hh])
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hl]

/-- One multiplier determines at most one base, even across different twists. -/
theorem fixed_multiplier (p : Twisted H X D A B c f)
    (q : Twisted H Z N G K u v)
    (hl : 200*L 2 ≤ L H) (ht : (heightThreshold (1/1000) : ℝ) ≤ L H) :
    X=Z := le_antisymm (q.fixed_le p hl ht) (p.fixed_le q hl ht)

private theorem raw_rad (p : Twisted H X D A B c f) :
    600*(L (radical ((X-1)*H+1))+L (radical (X*H+1))) ≤
      200*L X+800*L 2+1207*L H := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  have hh := p.hh
  have hh' : 0<H := by omega
  have ht : 0<H-1 := by omega
  have hp := Nat.mul_pos ha (pow_pos hc 6)
  have hq := Nat.mul_pos hb (pow_pos hf 6)
  have h₁ := rad_mono (Nat.mul_pos ht hp)
    (show (X-1)*H+1 ∣ (H-1)*(A*c^6) by rw [←p.hu]; exact dvd_mul_left ..)
  have h₂ := rad_mono (Nat.mul_pos (Nat.succ_pos H) hq)
    (show X*H+1 ∣ (H+1)*(B*f^6) by rw [←p.hv]; exact dvd_mul_left ..)
  have h₃ := lmono (Nat.succ_pos H) (show H+1≤2*H by omega)
  rw [lmul (by decide) hh'] at h₃
  linarith only [h₁,h₂,h₃,rad_mul ht hp,rad_mul (Nat.succ_pos H) hq,
    rad_le ht,rad_le (Nat.succ_pos H),lmono ht (Nat.sub_le H 1),p.rad_height]

private theorem raw_lower (p : Twisted H X D A B c f) :
    L X+L H ≤ L ((X-1)*H+1)+L 2 ∧ L X+L H ≤ L (X*H+1) := by
  have hx := p.pos.1
  have hh := p.hh
  have h₁ := Nat.mul_pos (show 0<X by omega) (show 0<H by omega)
  have h₂ := lmono h₁ (show X*H ≤ ((X-1)*H+1)*2 by
    nlinarith only [Nat.mul_le_mul_right H (show X≤2*(X-1) by omega)])
  rw [lmul (show 0<X by omega) (show 0<H by omega),
    lmul (Nat.succ_pos _) (by decide)] at h₂
  rw [←lmul (show 0<X by omega) (show 0<H by omega)]
  exact ⟨by rwa [lmul (show 0<X by omega) (show 0<H by omega)],lmono h₁ (Nat.le_succ _)⟩

theorem raw_gap {Y : ℕ} (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hy : 0<Y) (hd : ((X-1)*H+1)*(Z*J+1)+Y=(X*H+1)*((Z-1)*J+1))
    (hl : 1000*L 2 ≤ L X+L Z)
    (ht : 4*(heightThreshold (1/1000) : ℝ) ≤ L X+L Z) :
    65*(L X+L Z) < 100*(L Y+L H+L J) := by
  have h₁ := p.scales.1
  have h₂ := q.scales.1
  have h₃ : L (radical ((X-1)*H+1))+L (radical (X*H+1))+
      L (radical ((Z-1)*J+1))+L (radical (Z*J+1)) ≤
        341/1000*(L X+L Z)+2*(L H+L J) := by
    linarith only [p.raw_rad,q.raw_rad,h₁,h₂,hl,lpos (by decide : 1<(2:ℕ))]
  have h₄ : L X+L Z+L H+L J-L 2 ≤ L (X*H+1)+L ((Z-1)*J+1) := by
    linarith only [p.raw_lower.2,q.raw_lower.1]
  by_contra! h
  have h₅ : (heightThreshold (1/1000) : ℝ) ≤ L X+L Z+L H+L J-L 2-L Y := by
    linarith only [h,ht,hl,lpos (by decide : 1<(2:ℕ)),lpos p.hh,lpos q.hh]
  have h₆ := abc_gap (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.succ_pos _) (Nat.succ_pos _) h₃ h₄ hy hd h₅
  linarith only [h,h₆,hl,h₁,h₂,lpos (by decide : 1<(2:ℕ))]

private theorem fixed_base_le (p : Twisted H X D A B c f)
    (q : Twisted J X N G K u v)
    (hl : 500*L 2 ≤ L X) (ht : 2*(heightThreshold (1/1000) : ℝ) ≤ L X) : J ≤ H := by
  by_contra! hj
  have hd : ((X-1)*J+1)*(X*H+1)+(J-H)=(X*J+1)*((X-1)*H+1) := by
    have hx := p.pos.1
    have h₀ := Nat.sub_add_cancel (by omega : 1≤X)
    nlinarith only [Nat.sub_add_cancel hj.le,congrArg (·*J) h₀,congrArg (·*H) h₀]
  have h := q.raw_gap p (Nat.sub_pos_of_lt hj) hd (by linarith only [hl]) (by linarith only [ht])
  linarith only [h,p.scales.1,q.scales.1,lmono (Nat.sub_pos_of_lt hj) (Nat.sub_le J H),
    lpos p.pos.1]

/-- The base likewise determines the multiplier uniquely. -/
theorem fixed_base (p : Twisted H X D A B c f)
    (q : Twisted J X N G K u v)
    (hl : 500*L 2 ≤ L X) (ht : 2*(heightThreshold (1/1000) : ℝ) ≤ L X) :
    H=J := le_antisymm (q.fixed_base_le p hl ht) (p.fixed_base_le q hl ht)

end Twisted
end A211384ABC
