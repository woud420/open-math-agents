import A211384SixthCompare

/-!
# Multiplicative independence of two split ratios

When the exponents are coprime, equality of the cross powers writes
the reduced ratios as powers of the same fraction. Its denominator
must be larger than (H−1)/2. This rules out exponents at least four.
For smaller unequal exponents the two denominator heights conflict.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2500000

variable {H X D A B c f J Z N G K u v n m : ℕ}

theorem slope (p : Twisted H X D A B c f) :
    H*(A*c^6)+H*D=H*(B*f^6)+A*c^6+B*f^6 := by
  have hh := p.hh
  have hx := p.pos.1
  have h₁ : (H-1)*(A*c^6)+A*c^6=H*(A*c^6) := by
    rw [←add_one_mul,Nat.sub_add_cancel (by omega)]
  have h₂ : (X-1)*H+H=X*H := by
    rw [←add_one_mul,Nat.sub_add_cancel (by omega)]
  nlinarith only [h₁,congrArg (D*·) h₂,p.hu,p.hv]

theorem common (p : Twisted H X D A B c f) :
    (A*c^6).gcd (B*f^6) ∣ D := by
  let g := (A*c^6).gcd (B*f^6)
  have h₁ : g ∣ D*((X-1)*H+1) := by
    rw [p.hu]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have h₂ : g ∣ D*(X*H+1) := by
    rw [p.hv]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  have h₃ : g ∣ D*H := by
    have hx := p.pos.1
    have he : D*(X*H+1)=D*((X-1)*H+1)+D*H := by
      have h₄ := Nat.sub_add_cancel (by omega : 1≤X)
      nlinarith only [congrArg (fun t => D*t*H) h₄]
    exact (Nat.dvd_add_right h₁).mp (he ▸ h₂)
  rw [mul_add,mul_one,mul_comm X H,←mul_assoc] at h₂
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₃ _)).mp h₂

theorem factors (p : Twisted H X D A B c f) :
    0<A*c^6 ∧ 0<B*f^6 := by
  obtain ⟨_,ha,hb,hc,hf⟩ := p.pos
  exact ⟨Nat.mul_pos ha (pow_pos hc _),Nat.mul_pos hb (pow_pos hf _)⟩

theorem growth (p : Twisted H X D A B c f) :
    100*L H ≤ 35*L X ∧ 32*L X ≤ 100*L H ∧ 100*L D ≤ L H := by
  have h₁ := lmono (pow_pos (Nat.lt_trans Nat.zero_lt_one p.hh) 100) p.hx
  have h₂ := lmono (pow_pos (Nat.lt_trans Nat.zero_lt_one p.pos.1) 32) p.hy
  have h₃ := lmono (pow_pos p.hd 100) p.ht
  rw [lpow,lpow] at h₁ h₂
  rw [lpow] at h₃
  norm_num at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem far_base (p : Twisted H X D A B c f) (hh : 4≤H) : 2*H^2 < X := by
  by_contra! h
  have h₀ : (2:ℕ)^35 < H^30 := by
    exact lt_of_lt_of_le (by decide : (2:ℕ)^35 < 4^30) (Nat.pow_le_pow_left hh 30)
  have h₁ := p.hx.trans (Nat.pow_le_pow_left h 35)
  rw [mul_pow,←pow_mul,show H^100=H^30*H^70 by rw [←pow_add]] at h₁
  exact h₀.not_ge (Nat.le_of_mul_le_mul_right h₁ (pow_pos (by omega) _))

theorem strict_ratio (p : Twisted H X D A B c f) (hh : 4≤H) :
    B*f^6 < A*c^6 ∧ (H+2)*(B*f^6) < H*(A*c^6) := by
  have h₀ : H*D < A*c^6 := by
    have hx : 2*H<X := lt_trans (by nlinarith : 2*H < 2*H^2) (p.far_base hh)
    nlinarith only [p.heights.1,Nat.mul_lt_mul_of_pos_left hx p.hd]
  have h₁ : H*(B*f^6) < H*(A*c^6) := by nlinarith only [p.slope,h₀,Nat.zero_le (B*f^6)]
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  have h₃ : H*(B*f^6+H*D) < H*(A*c^6) := by
    have h₄ : D*(2*H^2) < D*X := Nat.mul_lt_mul_of_pos_left (p.far_base hh) p.hd
    have h₅ : H*(H+1)*D < A*c^6+B*f^6 := by
      nlinarith only [h₄,p.heights.1,p.heights.2.2.1,
        Nat.mul_le_mul_right D (show H*(H+1)≤2*H^2 by nlinarith)]
    nlinarith only [p.slope,h₅]
  exact ⟨h₂,by nlinarith only [p.slope,Nat.lt_of_mul_lt_mul_left h₃]⟩

private theorem primitive {E W : ℕ} (he : 0<E) (hw : 0<W) :
    ∃ e w g : ℕ, 0<e ∧ 0<w ∧ 0<g ∧ e.Coprime w ∧ E=g*e ∧ W=g*w ∧ g=E.gcd W := by
  let g := E.gcd W
  have hg : 0<g := Nat.gcd_pos_of_pos_left W he
  exact ⟨E/g,W/g,g,Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left ..)) hg,
    Nat.div_pos (Nat.le_of_dvd hw (Nat.gcd_dvd_right ..)) hg,hg,
    Nat.coprime_div_gcd_div_gcd hg,(Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm,rfl⟩

private theorem common_powers {E W T R : ℕ}
    (he : 0<E) (hw : 0<W) (ht : 0<T) (hr : 0<R)
    (hn : n.Coprime m) (h : E^n*R^m=W^n*T^m) :
    ∃ s t g k : ℕ, 0<s ∧ 0<t ∧ 0<g ∧ 0<k ∧
      E=g*s^m ∧ W=g*t^m ∧ T=k*s^n ∧ R=k*t^n ∧ k=T.gcd R := by
  obtain ⟨e,w,g,he',hw',hg,hg',hE,hW,_⟩ := primitive he hw
  obtain ⟨a,b,k,ha,hb,hk,hk',hT,hR,hk₀⟩ := primitive ht hr
  have hc := (hg'.pow_left n).pow_right n
  have hd := (hk'.pow_left m).pow_right m
  have heq : e^n*b^m=w^n*a^m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hg n) (pow_pos hk m))
    rw [hE,hW,hT,hR,mul_pow,mul_pow,mul_pow,mul_pow] at h
    nlinarith only [h]
  have h₁ : e^n=a^m := dvd_antisymm
    (hc.dvd_of_dvd_mul_left (by rw [←heq];exact dvd_mul_right ..))
    (hd.dvd_of_dvd_mul_right (by rw [heq];exact dvd_mul_left ..))
  have h₂ : w^n=b^m := by
    rw [←h₁,mul_comm (w^n)] at heq
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos he' n) heq).symm
  obtain ⟨s,hs,hs'⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hn h₁
  obtain ⟨t,ht₀,ht'⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hn h₂
  have hst : 0<s ∧ 0<t := by
    by_cases hm : m=0
    · have hn₀ : n=1 := by simpa [hm] using hn
      simp [hn₀] at hs' ht'
      omega
    exact ⟨Nat.pos_of_ne_zero fun h => by simp [hs,h,hm] at he',
      Nat.pos_of_ne_zero fun h => by simp [ht₀,h,hm] at hw'⟩
  exact ⟨s,t,g,k,hst.1,hst.2,hg,hk,by rw [hE,hs],by rw [hW,ht₀],
    by rw [hT,hs'],by rw [hR,ht'],hk₀⟩

private theorem term_lower {s t g : ℕ}
    (p : Twisted H X D A B c f) (hh : 4≤H)
    (ht : 0<t) (hg : 0<g)
    (hm : 0 < m) (he : A*c^6=g*s^m) (hw : B*f^6=g*t^m) :
    H ≤ 4*t := by
  have h₀ := (p.strict_ratio hh).1
  rw [he,hw] at h₀
  have h₁ : t<s := by
    by_contra! h
    exact h₀.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have h₂ : s*t^m ≤ t*s^m := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hr,pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (s*t) (Nat.pow_le_pow_left h₁.le r)]
  have h₃ : (H-1)*(A*c^6) ≤ (H+1)*(B*f^6) := by
    have h₄ : (H-1)*(A*c^6)+A*c^6=H*(A*c^6) := by
      rw [←add_one_mul,Nat.sub_add_cancel (by omega)]
    nlinarith only [p.slope,h₄,Nat.zero_le (H*D)]
  rw [he,hw] at h₃
  have h₄ : (H-1)*s^m ≤ (H+1)*t^m := by
    apply Nat.le_of_mul_le_mul_left _ hg
    nlinarith only [h₃]
  have h₅ : (H-1)*s ≤ (H+1)*t := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht m)
    nlinarith only [Nat.mul_le_mul_left (H-1) h₂,Nat.mul_le_mul_right t h₄]
  nlinarith only [h₅,Nat.mul_le_mul_left (H-1) (show t+1 ≤ s by omega),
    congrArg (·*t) (Nat.sub_add_cancel (by omega : 1≤H)),show H-1+1=H by omega,ht]

/-- At ordered multipliers, no reduced positive exponents n < m can identify
the two rational ratios by taking powers. This does not use ABC. -/
theorem independent (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hh : 4≤H) (hl : 100*L 2 ≤ L H) (hj : H ≤ J)
    (hn : n.Coprime m) (hm : n < m) :
    (A*c^6)^n*(K*v^6)^m ≠ (B*f^6)^n*(G*u^6)^m := by
  intro h
  obtain ⟨s,t,g,k,_,ht,hg,_,he,hw,_,hr,hk⟩ :=
    common_powers p.factors.1 p.factors.2 q.factors.1 q.factors.2 hn h
  have h₁ := p.term_lower hh ht hg (by omega : 0 < m) he hw
  have hx := Nat.lt_trans Nat.zero_lt_one p.pos.1
  have hz := Nat.lt_trans Nat.zero_lt_one q.pos.1
  have h₂ := lmono (show 0<H by omega) h₁
  rw [show (4:ℕ)=2^2 by decide,lmul (by decide) ht,lpow] at h₂
  norm_num at h₂
  have h₃ := lmono (pow_pos ht m)
    ((Nat.le_mul_of_pos_left (t^m) hg).trans (hw ▸ p.heights.2.2.2 : g*t^m ≤ 2*(D*X)))
  rw [lpow,lmul (by decide) (Nat.mul_pos p.hd hx),lmul p.hd hx] at h₃
  have h₄ := lpos (by decide : 1<(2:ℕ))
  have h₅ : 0≤L t := by simpa [L] using lmono (by decide : 0<1) (show 1≤t from ht)
  obtain ⟨_,h₆,h₇⟩ := p.growth
  have hm' : m≤3 := by
    by_contra! hm'
    have h₈ : 4≤(m:ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    linarith only [mul_le_mul_of_nonneg_right h₈ h₅,h₂,h₃,h₄,h₆,h₇,hl]
  have h₈ : k≤N := Nat.le_of_dvd q.hd (hk ▸ q.common)
  have h₉ : Z ≤ 2*t^n := by
    apply Nat.le_of_mul_le_mul_left _ q.hd
    have h₀ := q.heights.2.2.1
    rw [hr] at h₀
    nlinarith only [h₀,Nat.mul_le_mul_right (t^n) h₈]
  have h₁₀ := lmono hz h₉
  rw [lmul (by decide) (pow_pos ht _),lpow] at h₁₀
  have h₁₁ : 3*(n:ℝ)≤2*m := by exact_mod_cast (show 3*n≤2*m by omega)
  linarith only [h₃,h₄,h₆,h₇,h₁₀,mul_le_mul_of_nonneg_right h₁₁ h₅,
    lmono (show 0<H by omega) hj,q.growth.1,hl]

end A211384ABC.Twisted
