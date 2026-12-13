import A211384SixthCombined

/-!
# Common divisors when the bases are close

Every raw pair U,V divides a sixth power of a controlled integer S.
For two candidates, the cross values U₁V₂ and V₁U₂ have gcd
dividing gcd(S₁,S₂)⁶. The combined radical saves a full factor of
gcd(S₁,S₂), even when the common primes are repeated.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2700000

variable {H X D A B c f J Z N G K u v : ℕ}

def carrier (H A B c f : ℕ) := (H-1)*(H+1)*(A*B*(c*f))

theorem carrier_pos (p : Twisted H X D A B c f) :
    0<carrier H A B c f := by
  obtain ⟨_,ha,hb,hc,hf⟩ := p.pos
  have hh := Nat.sub_pos_of_lt p.hh
  unfold carrier
  positivity

theorem raw_cover (p : Twisted H X D A B c f) :
    ((X-1)*H+1)*(X*H+1) ∣ (carrier H A B c f)^6 := by
  have h₀ : ((X-1)*H+1)*(X*H+1) ∣ ((H-1)*(A*c^6))*((H+1)*(B*f^6)) := by
    rw [←p.hu,←p.hv]
    exact Nat.mul_dvd_mul (dvd_mul_left ..) (dvd_mul_left ..)
  apply h₀.trans
  unfold carrier
  rw [show (H-1)*(H+1)*(A*B*(c*f))=((H-1)*(H+1)*(A*B))*(c*f) by ring,
    mul_pow,show (H-1)*(A*c^6)*((H+1)*(B*f^6))=(H-1)*(H+1)*(A*B)*(c*f)^6 by
      rw [mul_pow];ring]
  exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 6≠0)) dvd_rfl

theorem carrier_size (p : Twisted H X D A B c f)
    (hl : 10000*L 2 ≤ L H) (hs : 332*L X < 1000*L H) :
    1000*L (carrier H A B c f) ≤ 3017*L H := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  have hx' := Nat.lt_trans Nat.zero_lt_one hx
  have h₁ := lmono (Nat.mul_pos ha (pow_pos hc 6)) p.heights.2.1
  have h₂ := lmono (Nat.mul_pos hb (pow_pos hf 6)) p.heights.2.2.2
  rw [lmul (by decide) (Nat.mul_pos p.hd hx'),lmul p.hd hx'] at h₁ h₂
  have h₃ := p.growth.2.2
  have h₄ := lmono (pow_pos (Nat.mul_pos ha hb) 100) p.hs
  rw [lpow,lmul ha hb] at h₄
  rw [lmul ha (pow_pos hc _),lpow] at h₁
  rw [lmul hb (pow_pos hf _),lpow] at h₂
  have hh₀ := Nat.lt_trans Nat.zero_lt_one p.hh
  have hh₁ := Nat.sub_pos_of_lt p.hh
  have h₅ := lmono (Nat.mul_pos hh₁ (Nat.succ_pos H))
    (show (H-1)*(H+1)≤H^2 by
      nlinarith only [congrArg (·*(H+1)) (Nat.sub_add_cancel p.hh.le)])
  rw [lpow] at h₅
  norm_num at h₁ h₂ h₄ h₅
  unfold carrier
  rw [lmul (Nat.mul_pos hh₁ (Nat.succ_pos H))
      (Nat.mul_pos (Nat.mul_pos ha hb) (Nat.mul_pos hc hf)),
    lmul (Nat.mul_pos ha hb) (Nat.mul_pos hc hf),lmul ha hb,lmul hc hf]
  linarith only [h₁,h₂,h₃,h₄,h₅,hl,hs,lpos p.hh]

private theorem carrier_rad {x z M N : ℕ} (hn : 0<N) (hm : 0<M)
    (hd : x*z ∣ M^6*N^6) :
    L (radical (x*z))+L (M.gcd N) ≤ L M+L N := by
  have h₁ := rad_mono (Nat.mul_pos (pow_pos hm 6) (pow_pos hn 6)) hd
  rw [←mul_pow,rad_pow _ (by decide)] at h₁
  have h₂ := combined_loss (by decide : 0<1) hm (by decide : 0<1) hn
  rw [one_mul,one_mul,show L (radical 1)=0 by simp [radical,L],
    zero_add,show L 1=0 by simp [L]] at h₂
  linarith only [h₁,h₂,rad_le hm]

theorem carrier_cross {Y : ℕ} (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hy : 0<Y)
    (he : ((X-1)*H+1)*(Z*J+1)+Y=(X*H+1)*((Z-1)*J+1))
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L ((X*H+1)*((Z-1)*J+1))-L Y) :
    (1-1/10000)*L ((X*H+1)*((Z-1)*J+1)) +
      L ((carrier H A B c f).gcd (carrier J G K u v)) <
      L (carrier H A B c f)+L (carrier J G K u v)+L Y := by
  have hx := Nat.mul_pos (Nat.succ_pos ((X-1)*H)) (Nat.succ_pos (Z*J))
  have hd : ((X-1)*H+1)*(Z*J+1)*((X*H+1)*((Z-1)*J+1)) ∣
      (carrier H A B c f)^6*(carrier J G K u v)^6 := by
    rw [show ((X-1)*H+1)*(Z*J+1)*((X*H+1)*((Z-1)*J+1))=
      ((X-1)*H+1)*(X*H+1)*(((Z-1)*J+1)*(Z*J+1)) by ring]
    exact Nat.mul_dvd_mul p.raw_cover q.raw_cover
  linarith only [combined (by norm_num) (by norm_num) hx hy he ht,
    carrier_rad q.carrier_pos p.carrier_pos hd]

theorem raw_identity (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z) :
    ∃ y : ℕ, 0<y ∧ ((X-1)*H+1)*(Z*J+1)+y=(X*H+1)*((Z-1)*J+1) ∧
      y+J=(Z-X)*H*J+H ∧ y≤2*(Z-X)*H*J := by
  have hh := p.hh
  have hj := q.hh
  have hx' := p.pos.1
  have hz' := q.pos.1
  have h₁ : ((X-1)*H+1)*(Z*J+1)+((Z-X)*H*J+H) =
      (X*H+1)*((Z-1)*J+1)+J := by
    nlinarith only [congrArg (·*(H*(Z*J+1))) (Nat.sub_add_cancel hx'.le),
      congrArg (·*(J*(X*H+1))) (Nat.sub_add_cancel hz'.le),
      congrArg (·*(H*J)) (Nat.sub_add_cancel hx.le)]
  have h₂ : H≤(Z-X)*H*J :=
    (Nat.le_mul_of_pos_left H (by omega : 0<Z-X)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h₃ : J≤(Z-X)*H*J := Nat.le_mul_of_pos_left J
    (Nat.mul_pos (by omega) (by omega))
  refine ⟨(Z-X)*H*J+H-J,by omega,by omega,by omega,?_⟩
  nlinarith only [h₂,Nat.sub_le ((Z-X)*H*J+H) J]

theorem raw_sizes (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z) {y : ℕ} (hy : 0<y) (hy' : y≤2*(Z-X)*H*J) :
    L y ≤ L 2+L (Z-X)+L H+L J ∧
      L X+L Z+L H+L J-L 2 ≤ L ((X*H+1)*((Z-1)*J+1)) := by
  have hh := p.hh
  have hj := q.hh
  have hx' := p.pos.1
  have hz' := q.pos.1
  have hx₀ : 0<X := by omega
  have hz₀ : 0<Z := by omega
  have hh₀ : 0<H := by omega
  have hj₀ : 0<J := by omega
  have hd : 0<Z-X := by omega
  have h₁ := lmono hy hy'
  rw [lmul (Nat.mul_pos (Nat.mul_pos (by decide) hd) hh₀) hj₀,
    lmul (Nat.mul_pos (by decide) hd) hh₀,lmul (by decide) hd] at h₁
  have h₂ := lmono (Nat.mul_pos hx₀ hh₀) (Nat.le_succ _)
  have h₃ := lmono (Nat.mul_pos hz₀ hj₀)
    (show Z*J≤((Z-1)*J+1)*2 by
      nlinarith only [Nat.mul_le_mul_right J (show Z≤2*(Z-1) by omega)])
  rw [lmul hx₀ hh₀] at h₂
  rw [lmul hz₀ hj₀,lmul (Nat.succ_pos _) (by decide)] at h₃
  rw [lmul (Nat.succ_pos _) (Nat.succ_pos _)]
  exact ⟨h₁,by linarith only [h₂,h₃]⟩

theorem base_gap (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J) :
    35*L ((carrier H A B c f).gcd (carrier J G K u v)) <
      35*L (Z-X)+L H+L J := by
  obtain ⟨y,hy,he,_,hy'⟩ := raw_identity p q hx
  obtain ⟨h₁,h₂⟩ := raw_sizes p q hx hy hy'
  have h₃ := lmono (Nat.sub_pos_of_lt hx) (Nat.sub_le Z X)
  have h₄ : (heightThreshold (1/10000) : ℝ) ≤ L ((X*H+1)*((Z-1)*J+1))-L y := by
    linarith only [hl,ht,hx₁,h₁,h₂,h₃,lpos p.hh]
  have h₅ := carrier_cross p q hy he h₄
  linarith only [hl,hl',hx₁,hz₁,h₁,h₂,h₅,p.carrier_size hl hx₂,
    q.carrier_size hl' hz₂,lpos p.hh,lpos q.hh]

end A211384ABC.Twisted
