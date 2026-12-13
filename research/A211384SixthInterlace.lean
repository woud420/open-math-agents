import A211384SixthPowerGap

/-!
# Interlacing of the four normalized split values

If the base values are very close, then a later multiplier puts
both split values strictly between those at the earlier multiplier.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 1800000

variable {H X D A B c f J Z N G K u v : ℕ}

private theorem dominate {d t : ℕ} (hh : 1<H) (hl : 10000*L 2≤L H)
    (hx : 1<X) (hx' : 999*L H < 334*L X)
    (hd : d^10≤H^19) (ht : H^19 < t^20) :
    4*H^2*d < (X-1)*t := by
  have hp := Nat.lt_trans Nat.zero_lt_one hh
  have ht' : 0<t := by
    by_contra! h
    simp [show t=0 by omega] at ht
  have hx₀ : 0<X-1 := by omega
  by_cases h : d=0
  · rw [h,mul_zero]
    exact Nat.mul_pos hx₀ ht'
  have hd' := Nat.pos_of_ne_zero h
  have h₁ := lmono (pow_pos hd' 10) hd
  have h₂ := lmono (pow_pos hp 19) ht.le
  have h₃ := lmono (Nat.lt_trans Nat.zero_lt_one hx) (show X≤2*(X-1) by omega)
  by_contra! h
  have h₄ := lmono (Nat.mul_pos hx₀ ht') h
  rw [lmul (by decide) hx₀] at h₃
  rw [lmul hx₀ ht',lmul (by positivity) hd',lmul (by decide) (pow_pos hp 2),
    show L 4=2*L 2 by simpa using lpow 2 2] at h₄
  simp only [lpow] at h₁ h₂ h₄
  norm_num at h₁ h₂ h₄
  linarith only [hl,hx',h₁,h₂,h₃,h₄,lpos hh]

private theorem outer {E W T V d : ℕ}
    (hh : 1<H) (hj : H<J) (hj' : J≤2*H) (hx : 1<X) (hz : 1<Z)
    (hd : 0<D) (hn : 0<N) (he : D*((X-1)*H+1)=(H-1)*E)
    (hw : D*(X*H+1)=(H+1)*W)
    (ht : N*((Z-1)*J+1)=(J-1)*T) (hv : N*(Z*J+1)=(J+1)*V)
    (hd₀ : X≤Z+d) (hd₁ : Z≤X+d)
    (hx' : 4*H^2*d < (X-1)*(J-H)) (hz' : 4*H^2*d < (Z-1)*(J-H)) :
    N*W < D*V ∧ D*T < N*E := by
  have h₀ := Nat.sub_add_cancel hj.le
  have h₁ : X-1+1=X := by omega
  have h₂ : Z-1+1=Z := by omega
  have h₃ : H-1+1=H := by omega
  have h₄ : J-1+1=J := by omega
  constructor
  · have h₅ : J*(H+1)≤4*H^2 := by
      linarith only [Nat.mul_le_mul hj' (show H+1≤2*H by omega)]
    have h₆ : (X*H+1)*(J+1) < (Z*J+1)*(H+1) := by
      linarith only [Nat.mul_le_mul_right d h₅,Nat.mul_le_mul_left (J*(H+1)) hd₀,
        hx',h₀,congrArg (·*X) h₀,congrArg (·*(J-H)) h₁]
    apply Nat.lt_of_mul_lt_mul_left (a:=(H+1)*(J+1))
    linarith only [Nat.mul_lt_mul_of_pos_left h₆ (Nat.mul_pos hd hn),
      congrArg (fun x => N*(J+1)*x) hw,congrArg (fun z => D*(H+1)*z) hv]
  have h₅ : H*(J-1)≤4*H^2 := by
    linarith only [Nat.mul_le_mul_left H (show J-1≤4*H by omega)]
  have h₆ : ((Z-1)*J+1)*(H-1) < ((X-1)*H+1)*(J-1) := by
    linarith only [Nat.mul_le_mul_right d h₅,
      Nat.mul_le_mul_left (H*(J-1)) (show Z-1≤X-1+d by omega),hz',
      congrArg (·*(J*(Z-1))) h₃,congrArg (·*(H*(Z-1))) h₄,
      congrArg (·*(Z-1)) h₀, h₃,h₄,hj]
  apply Nat.lt_of_mul_lt_mul_left (a:=(H-1)*(J-1))
  linarith only [Nat.mul_lt_mul_of_pos_left h₆ (Nat.mul_pos hd hn),
    congrArg (fun x => N*(J-1)*x) he,congrArg (fun z => D*(H-1)*z) ht]

theorem interlace (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hj : H<J) (hj' : J≤2*H) (hl : 10000*L 2≤L H)
    (h₀ : (heightThreshold (1/1000) : ℝ) ≤ L H)
    (hx : 332*L X < 1000*L H) (hx' : 999*L H < 334*L X)
    (hz' : 999*L J < 334*L Z) (hd : (Nat.dist X Z)^10 ≤ H^19) :
    N*(B*f^6) < D*(K*v^6) ∧ D*(K*v^6) < D*(G*u^6) ∧ D*(G*u^6) < N*(A*c^6) := by
  have hp := Nat.lt_trans Nat.zero_lt_one p.hh
  have ht : H^19 < (J-H)^20 := by
    apply (p.power_gap q hj hl h₀ hx hx').resolve_right
    have h := Nat.pow_le_pow_left hd 2
    rw [←pow_mul,←pow_mul] at h
    exact not_lt.mpr (h.trans (Nat.pow_le_pow_right hp (by decide : 19*2≤39)))
  have h₁ := dominate p.hh hl p.pos.1 hx' hd ht
  have h₂ := dominate p.hh hl q.pos.1 (by linarith only [hz',lmono hp hj.le]) hd ht
  have h₃ : X≤Z+Nat.dist X Z ∧ Z≤X+Nat.dist X Z := by
    unfold Nat.dist
    omega
  have h₄ := outer p.hh hj hj' p.pos.1 q.pos.1 p.hd q.hd p.hu p.hv q.hu q.hv h₃.1 h₃.2 h₁ h₂
  have hh : 4≤J := by
    by_contra! h
    linarith only [hl,lmono hp (show H≤2 by omega),lpos p.hh]
  exact ⟨h₄.1,Nat.mul_lt_mul_of_pos_left (q.strict_ratio hh).1 p.hd,h₄.2⟩

end A211384ABC.Twisted
