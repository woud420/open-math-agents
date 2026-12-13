import A211384SixthCombined

/-!
# How close split ratios restrict common roots

For H<J≤2H, write Δ=J−H and E₁,W₁,E₂,W₂ for the two split pairs.
The cross difference is positive and at most 12 Δ E₁W₂/H².
ABC then gives a lower bound on the radical of E₁W₁E₂W₂, forcing a
small gcd even if the two twists differ.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2900000

variable {H X D A B c f J Z N G K u v : ℕ}

private theorem spacing {E W U V : ℕ}
    (hh : 4≤H) (hj : H<J) (hd : 0<D) (hn : 0<N)
    (h₁ : H*E+H*D=H*W+E+W) (h₂ : J*U+J*N=J*V+U+V)
    (hw : D*H^2<W) (hv : N*J^2<V) (he : W<E) :
    ∃ y, 0<y ∧ W*U+y=E*V ∧ H^2*y ≤ 12*(J-H)*(E*V) := by
  have hh' : 1<H := by omega
  have hj' : 1<J := by omega
  have hw' : 0<W := lt_trans (by positivity) hw
  have hv' : 0<V := lt_trans (by positivity) hv
  have hg : 0<J-H := Nat.sub_pos_of_lt hj
  have he₁ : (H-1)*E+H*D=(H+1)*W := by
    nlinarith only [h₁,congrArg (·*E) (Nat.sub_add_cancel hh'.le)]
  have he₂ : (J-1)*U+J*N=(J+1)*V := by
    nlinarith only [h₂,congrArg (·*U) (Nat.sub_add_cancel hj'.le)]
  have h₃ : (H+1)*(J-1)=(J+1)*(H-1)+2*(J-H) := by
    have h₄ := Nat.sub_add_cancel hh'.le
    have h₅ := Nat.sub_add_cancel hj'.le
    nlinarith only [congrArg (·*(J+1)) h₄,congrArg (·*(H+1)) h₅,
      Nat.sub_add_cancel hj.le]
  let R := (H-1)*(J-1)
  have h₄ : R*(E*V)+H*D*(J-1)*V =
      R*(W*U)+2*(J-H)*(W*V)+J*N*(H-1)*W := by
    unfold R
    nlinarith only [congrArg (·*((J-1)*V)) he₁,congrArg (·*((H-1)*W)) he₂,
      congrArg (·*(W*V)) h₃]
  have h₅ : J-1 ≤ (J-H)*H := by
    have h := Nat.mul_le_mul_left (H-1) (show 1≤J-H by omega)
    nlinarith only [h,Nat.sub_add_cancel hj.le,Nat.sub_add_cancel hh'.le,
      Nat.sub_add_cancel hj'.le,congrArg (·*(J-H)) (Nat.sub_add_cancel hh'.le)]
  have h₆ : H*D*(J-1) < (J-H)*W := by
    nlinarith only [Nat.mul_le_mul_left (H*D) h₅,Nat.mul_lt_mul_of_pos_left hw hg]
  have h₇ : J*N*(H-1) ≤ (J-H)*V := by
    apply le_trans _ (Nat.le_mul_of_pos_left V hg)
    nlinarith only [hv,Nat.mul_le_mul_left (J*N) (show H-1≤J by omega)]
  have h₈ : W*U<E*V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R)
    nlinarith only [h₄,Nat.mul_lt_mul_of_pos_right h₆ hv',
      Nat.zero_le (J*N*(H-1)*W),Nat.zero_le ((J-H)*(W*V))]
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h₈.le
  have h₉ : R*y ≤ 3*(J-H)*(W*V) := by
    nlinarith only [h₄,congrArg (R*·) hy,Nat.mul_le_mul_right W h₇,
      Nat.zero_le (H*D*(J-1)*V)]
  have h₁₀ : H^2 ≤ 4*R := by
    have h := Nat.mul_le_mul (show H≤2*(H-1) by omega) (show H≤2*(J-1) by omega)
    unfold R
    nlinarith only [h]
  refine ⟨y,by omega,hy.symm,?_⟩
  nlinarith only [Nat.mul_le_mul_right y h₁₀,h₉,
    Nat.mul_le_mul_left ((J-H)*V) he.le]

private theorem square (p : Twisted H X D A B c f) (hh : 4≤H) :
    D*H^2 < B*f^6 := by
  nlinarith only [p.heights.2.2.1,Nat.mul_lt_mul_of_pos_left (p.far_base hh) p.hd]

theorem mixed_spacing (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hh : 4≤H) (hj : H<J) :
    ∃ y, 0<y ∧ B*f^6*(G*u^6)+y=A*c^6*(K*v^6) ∧
      H^2*y ≤ 12*(J-H)*(A*c^6*(K*v^6)) :=
  spacing hh hj p.hd q.hd p.slope q.slope (p.square hh)
    (q.square (by omega)) (p.strict_ratio hh).1

private theorem near_log {a b y : ℕ}
    (hh : 1<H) (hj : H<J) (hj' : J≤2*H)
    (ha : 0<a) (hy : 0<y) (he : a+y=b)
    (hgap : H^2*y ≤ 12*(J-H)*b) (hs : L b ≤ 9*L H)
    (hl : 10000*L 2 ≤ L H) (ht : 2*(heightThreshold (1/10000) : ℝ) ≤ L H) :
    2*L H < L (radical (a*b))+L (J-H)+1/500*L H := by
  have hh₀ := Nat.lt_trans Nat.zero_lt_one hh
  have hd : 0<J-H := Nat.sub_pos_of_lt hj
  have hb : 0<b := by omega
  have h₁ := lmono (Nat.mul_pos (pow_pos hh₀ 2) hy) hgap
  rw [lmul (pow_pos hh₀ 2) hy,lpow,lmul (Nat.mul_pos (by decide) hd) hb,
    lmul (by decide) hd] at h₁
  have h₂ := lmono (by decide : 0<12) (by decide : 12≤(2:ℕ)^4)
  rw [lpow] at h₂
  norm_num at h₁ h₂
  have h₃ := lmono hd (show J-H≤H by omega)
  have h₄ : (heightThreshold (1/10000) : ℝ)≤L b-L y := by
    linarith only [hl,ht,h₁,h₂,h₃,lpos hh]
  have h₅ := combined (by norm_num) (by norm_num) ha hy he h₄
  linarith only [hl,h₁,h₂,h₅,hs,lpos hh]

private theorem total_rad {U V M N : ℕ}
    (hu : 0<U) (hv : 0<V) (hm : 0 < M) (hn : 0<N) :
    L (radical (U*M^6*(V*N^6))) + L (M.gcd N) ≤ L U+L V+L M+L N := by
  have h := combined_loss (by decide : 0<1) hm (by decide : 0<1) hn
  rw [one_mul,one_mul,show L (radical 1)=0 by simp [radical,L],zero_add,show L 1=0 by simp [L]] at h
  have h₁ := rad_mul (Nat.mul_pos hu hv) (pow_pos (Nat.mul_pos hm hn) 6)
  rw [rad_pow _ (by decide)] at h₁
  rw [show U*M^6*(V*N^6)=U*V*(M*N)^6 by rw [mul_pow];ring]
  linarith only [h,h₁,rad_le hm,rad_mul hu hv,rad_le hu,rad_le hv]

private theorem size_control (p : Twisted H X D A B c f)
    (hl : 10000*L 2 ≤ L H) (hs : 332*L X < 1000*L H) :
    L (A*c^6) ≤ 4*L H ∧ L (B*f^6) ≤ 4*L H ∧
      1000*(L (A*B)+L (c*f)) ≤ 1017*L H := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  have hx' := Nat.lt_trans Nat.zero_lt_one hx
  have h₁ := lmono (Nat.mul_pos ha (pow_pos hc 6)) p.heights.2.1
  have h₂ := lmono (Nat.mul_pos hb (pow_pos hf 6)) p.heights.2.2.2
  rw [lmul (by decide) (Nat.mul_pos p.hd hx'),lmul p.hd hx'] at h₁ h₂
  have h₃ := p.growth.2.2
  have h₄ := lmono (pow_pos (Nat.mul_pos ha hb) 100) p.hs
  rw [lpow,lmul ha hb] at h₄
  norm_num at h₄
  refine ⟨by linarith only [h₁,h₃,hl,hs,lpos p.hh],
    by linarith only [h₂,h₃,hl,hs,lpos p.hh],?_⟩
  rw [lmul ha hb,lmul hc hf]
  rw [lmul ha (pow_pos hc _),lpow] at h₁
  rw [lmul hb (pow_pos hf _),lpow] at h₂
  norm_num at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄,hl,hs,lpos p.hh]

/-- If two multipliers are close, the products of the two sixth roots
share only a small divisor, uniformly in the twists. -/
theorem nearby (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hh : 4≤H) (hj : H<J) (hj' : J≤2*H)
    (hl : 10000*L 2 ≤ L H) (ht : 2*(heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx : 332*L X < 1000*L H) (hz : 332*L Z < 1000*L J) :
    25*L ((c*f).gcd (u*v)) < 25*L (J-H)+L H ∧
      25*L (radical ((A*c^6*(B*f^6)).gcd (G*u^6*(K*v^6)))) < 25*L (J-H)+L H := by
  obtain ⟨y,hy,he,hg⟩ := mixed_spacing p q hh hj
  have hh₀ : 0<H := by omega
  have h₀ := lmono hh₀ hj.le
  have h₁ := lmono (hh₀.trans hj) hj'
  rw [lmul (by decide) hh₀] at h₁
  obtain ⟨ha,_,h₂⟩ := size_control p hl hx
  obtain ⟨_,hk,h₃⟩ := size_control q (hl.trans h₀) hz
  have h₄ : L (A*c^6*(K*v^6)) ≤ 9*L H := by
    rw [lmul p.factors.1 q.factors.2]
    linarith only [ha,hk,hl,h₁,lpos p.hh]
  have h₅ := near_log p.hh hj hj' (Nat.mul_pos p.factors.2 q.factors.1)
    hy he hg h₄ hl ht
  rw [show B*f^6*(G*u^6)*(A*c^6*(K*v^6))=A*c^6*(B*f^6)*(G*u^6*(K*v^6))
    by ring] at h₅
  obtain ⟨_,ha₀,hb₀,hc₀,hf₀⟩ := p.pos
  obtain ⟨_,hg₀,hk₀,hu₀,hv₀⟩ := q.pos
  have h₆ := total_rad (Nat.mul_pos ha₀ hb₀) (Nat.mul_pos hg₀ hk₀)
    (Nat.mul_pos hc₀ hf₀) (Nat.mul_pos hu₀ hv₀)
  rw [show A*B*(c*f)^6*(G*K*(u*v)^6)=A*c^6*(B*f^6)*(G*u^6*(K*v^6))
    by rw [mul_pow,mul_pow];ring] at h₆
  constructor
  · linarith only [h₁,h₂,h₃,h₅,h₆,hl,lpos p.hh]
  let S := A*c^6*(B*f^6)
  let R := G*u^6*(K*v^6)
  have hs := Nat.mul_pos p.factors.1 p.factors.2
  have hr := Nat.mul_pos q.factors.1 q.factors.2
  have h₇ : radical (S.gcd R)*radical (S*R)=radical S*radical R :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul S R id
  have h₈ := congrArg L h₇
  rw [lmul (rad_pos (Nat.gcd_pos_of_pos_left _ hs)) (rad_pos (Nat.mul_pos hs hr)),
    lmul (rad_pos hs) (rad_pos hr)] at h₈
  dsimp [S,R] at h₈
  linarith only [h₁,h₅,h₈,hx,hz,hl,p.rad_height,q.rad_height,lpos p.hh,
    rad_mul p.factors.1 p.factors.2,rad_mul q.factors.1 q.factors.2]

end A211384ABC.Twisted
