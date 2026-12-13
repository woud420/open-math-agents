import A211384SixthLogarithm

/-!
# Upper bounds on a cross-power difference at a rational ratio

Assume J/H=m/n. The main terms of n log(E₁/W₁) and m log(E₂/W₂)
cancel. Accordingly the relative difference of the two cross powers
is at most 12m/H^(5/2).
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2800000

variable {H X D A B c f J Z N G K u v n m T : ℕ}

private theorem quadratic_size (p : Twisted H X D A B c f) :
    H^5 ≤ X^2 := by
  apply (Nat.pow_left_strictMono (by decide : 20≠0)).le_iff_le.mp
  rw [←pow_mul,←pow_mul]
  exact p.hx.trans (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one p.pos.1) (by decide))

private theorem approximate {R : ℝ} (p : Twisted H X D A B c f)
    (hr : 0<R) (hr' : R^2≤(H:ℝ)^5) :
    |L (A*c^6)-L (B*f^6)-2/(H:ℝ)| ≤ 6/R := by
  have h₁ : R≤X := le_of_sq_le_sq (hr'.trans (by exact_mod_cast p.quadratic_size)) (by positivity)
  have h₂ : R≤(H:ℝ)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hr'.trans (by rw [←pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast p.hh.le) (by decide))
  apply p.log_ratio.trans
  exact (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) hr h₂)
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hr h₁)).trans (by
      rw [←add_div];norm_num)

private theorem cross_log (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hj : H≤J) (hm : n ≤ m) (he : n*J=m*H) (hm' : m≤T) :
    |L ((A*c^6)^n*(K*v^6)^m)-L ((B*f^6)^n*(G*u^6)^m)| ≤
      (12*T)/(Real.sqrt ((H:ℝ)^5)) := by
  let R := Real.sqrt ((H:ℝ)^5)
  have hh : 0<H := Nat.lt_trans Nat.zero_lt_one p.hh
  have hJ : 0<J := hh.trans_le hj
  have hr : 0<R := by unfold R; positivity
  have hr' : R^2=(H:ℝ)^5 := Real.sq_sqrt (by positivity)
  have h₁ := approximate p hr hr'.le
  have h₂ := approximate q hr (hr'.le.trans (by exact_mod_cast Nat.pow_le_pow_left hj 5))
  have h₃ : n*(2/(H:ℝ))=m*(2/(J:ℝ)) := by
    field_simp
    nlinarith only [show (n:ℝ)*J=m*(H:ℝ) by exact_mod_cast he]
  have hn₀ : (n:ℝ) ≤ T := by exact_mod_cast hm.trans hm'
  have hm₀ : (m:ℝ) ≤ T := by exact_mod_cast hm'
  rw [lmul (pow_pos p.factors.1 n) (pow_pos q.factors.2 m),
    lmul (pow_pos p.factors.2 n) (pow_pos q.factors.1 m),lpow,lpow,lpow,lpow,
    show n*L (A*c^6)+m*L (K*v^6)-(n*L (B*f^6)+m*L (G*u^6))=
      n*(L (A*c^6)-L (B*f^6)-2/(H:ℝ))-m*(L (G*u^6)-L (K*v^6)-2/(J:ℝ))
      by linarith only [h₃]]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  calc
    _ ≤ T*(6/R)+T*(6/R) := by gcongr
    _ = _ := by unfold R;ring

private theorem ratio_gap {x y z : ℕ} (hx : 0<x) (hy : 0<y)
    (hh : 0<H) (ht : 0<T)
    (hz : x+y=z) (hc : |L x-L z| ≤ (12*T)/Real.sqrt ((H:ℝ)^5)) :
    5*L H ≤ 2*(L z-L y+L (12*T)) := by
  have hz' : 0<z := by omega
  have hi : 0<Real.sqrt ((H:ℝ)^5) := by positivity
  have h₁ : (y:ℝ) ≤ z*(L z-L x) := by
    have h := log_error hx (show x≤z by omega)
    rw [show (z:ℝ)-x=y by
      have ht' : (x:ℝ)+y=z := by exact_mod_cast hz
      linarith] at h
    exact h
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self (L z-L x)).trans ((abs_sub_comm (L z) (L x)).trans_le hc)) (Nat.cast_nonneg z))
  rw [←mul_div_assoc] at h₂
  have h₃ := (le_div_iff₀ hi).mp h₂
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h₄
  have h₅ := lmono (Nat.mul_pos (pow_pos hy 2) (pow_pos hh 5))
    (show y^2*H^5 ≤ (z*(12*T))^2 by exact_mod_cast h₄)
  rw [lmul (pow_pos hy 2) (pow_pos hh 5),lpow,lpow,lpow,
    lmul hz' (Nat.mul_pos (by decide) ht)] at h₅
  norm_num at h₅
  linarith only [h₅]

private theorem sizes (p : Twisted H X D A B c f) (hl : 100*L 2≤L H) :
    L (A*c^6) ≤ 4*L H ∧ L (B*f^6) ≤ 4*L H ∧
      100*(L (radical (A*c^6))+L (radical (B*f^6))) ≤ 107*L H := by
  have hx := Nat.lt_trans Nat.zero_lt_one p.pos.1
  have h₁ := lmono p.factors.1 p.heights.2.1
  have h₂ := lmono p.factors.2 p.heights.2.2.2
  rw [lmul (by decide) (Nat.mul_pos p.hd hx),lmul p.hd hx] at h₁ h₂
  obtain ⟨_,h₃,h₄⟩ := p.growth
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,p.rad_height,h₁,h₂,h₃,h₄,lpos p.hh]

private theorem powers {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hn : 0<n) (hm : 0 < m) (hn' : n ≤ T) (hm' : m ≤ T)
    (hs : L x + L y ≤ 10*L H) :
    L (x^n*y^m) ≤ 10*T*L H ∧ L (radical (x^n*y^m)) ≤ L (radical x)+L (radical y) := by
  constructor
  · have hx' : 0≤ L x := by simpa [L] using lmono (by decide) (show 1≤x from hx)
    have hy' : 0≤ L y := by simpa [L] using lmono (by decide) (show 1≤y from hy)
    have hn'' : (n:ℝ)≤T := by exact_mod_cast hn'
    have hm'' : (m:ℝ)≤T := by exact_mod_cast hm'
    rw [lmul (pow_pos hx _) (pow_pos hy _),lpow,lpow]
    nlinarith only [mul_le_mul_of_nonneg_right hn'' hx',mul_le_mul_of_nonneg_right hm'' hy',
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg T)]
  have h := rad_mul (pow_pos hx n) (pow_pos hy m)
  rwa [rad_pow _ hn,rad_pow _ hm] at h

private theorem abc_cross {x z : ℕ}
    (hx : 0<x) (hxz : x<z) (hh : 1<H) (ht : 0<T)
    (hl : 100*L (12*T) ≤ L H)
    (ht' : (heightThreshold (1/(100*T)) : ℝ) ≤ L H)
    (hs : L z ≤ 10*T*L H)
    (hr : L (radical x)+L (radical z) ≤ 22/10*L H)
    (hc : |L x-L z| ≤ (12*T)/Real.sqrt ((H:ℝ)^5)) : False := by
  obtain ⟨y,he⟩ := Nat.exists_eq_add_of_le hxz.le
  have hy : 0<y := by omega
  have h₁ := ratio_gap hx hy (Nat.lt_trans Nat.zero_lt_one hh) ht he.symm hc
  have h₂ : (heightThreshold (1/(100*T)) : ℝ) ≤ L z-L y := by
    linarith only [h₁,ht',hl,lpos hh]
  have h₃ : 1≤(T:ℝ) := by exact_mod_cast ht
  have h₄ : 1/(100*(T:ℝ)) < 1/2 := by
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h₅ := difference (by positivity) h₄ hx hy he.symm h₂
  have h₆ : 1/(100*(T:ℝ))*L z ≤ 1/10*L H := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [hs]
  linarith only [h₁,h₅,h₆,hr,hl,lpos hh]

/-- A bounded reduced multiplier ratio is impossible above explicit
logarithmic thresholds. -/
theorem no_ray (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hh : 4≤H) (hj : H≤J)
    (hn : 0<n) (hm : n < m) (hm' : m ≤ T) (hc : n.Coprime m)
    (hl : 100*L (12*T) ≤ L H)
    (ht : (heightThreshold (1/(100*T)) : ℝ) ≤ L H) :
    n*J ≠ m*H := by
  intro he
  have hm₀ : 0 < m := hn.trans hm
  have ht₀ : 0<T := hm₀.trans_le hm'
  have hh₀ : 0<H := by omega
  have hl₀ : 100*L 2 ≤ L H := by
    linarith only [hl,lmono (by decide : 0<2) (show 2≤12*T by omega)]
  have hj₀ := lmono hh₀ hj
  have hj₁ : 100*L J≤101*L H := by
    have hj₂ : J≤(12*T)*H := calc
      _ ≤ n*J := Nat.le_mul_of_pos_left J hn
      _ = m*H := he
      _ ≤ _ := Nat.mul_le_mul_right H (by omega)
    have hj₃ := lmono (Nat.lt_trans Nat.zero_lt_one q.hh) hj₂
    rw [lmul (Nat.mul_pos (by decide) ht₀) hh₀] at hj₃
    linarith only [hl,hj₃]
  obtain ⟨ha,hb,h₁⟩ := sizes p hl₀
  obtain ⟨hg,hk,h₂⟩ := sizes q (hl₀.trans hj₀)
  obtain ⟨h₃,h₄⟩ := powers (H:=H) p.factors.1 q.factors.2 hn hm₀ (hm.le.trans hm') hm'
    (by linarith only [ha,hk,hj₁,lpos p.hh])
  obtain ⟨h₅,h₆⟩ := powers (H:=H) p.factors.2 q.factors.1 hn hm₀ (hm.le.trans hm') hm'
    (by linarith only [hb,hg,hj₁,lpos p.hh])
  have h₇ := cross_log p q hj hm.le he hm'
  rcases lt_or_gt_of_ne (independent p q hh hl₀ hj hc hm) with h|h
  · exact abc_cross (Nat.mul_pos (pow_pos p.factors.1 _) (pow_pos q.factors.2 _))
      h p.hh ht₀ hl ht h₅ (by linarith only [h₁,h₂,h₄,h₆,hj₁,lpos p.hh]) h₇
  rw [abs_sub_comm] at h₇
  exact abc_cross (Nat.mul_pos (pow_pos p.factors.2 _) (pow_pos q.factors.1 _))
    h p.hh ht₀ hl ht h₃ (by linarith only [h₁,h₂,h₄,h₆,hj₁,lpos p.hh]) h₇

theorem reduced_gap (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hh : 4≤H) (hj : H<J)
    (hl : 100*L (12*T) ≤ L H)
    (ht : (heightThreshold (1/(100*T)) : ℝ) ≤ L H) :
    T < J/(H.gcd J) := by
  let d := H.gcd J
  have hd : 0<d := Nat.gcd_pos_of_pos_left J (by omega)
  have hn : 0<H/d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..)) hd
  have h₁ : d*(H/d)=H := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₂ : d*(J/d)=J := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hm : H/d < J/d := Nat.lt_of_mul_lt_mul_left (a:=d) (by rw [h₁,h₂];exact hj)
  by_contra! h
  apply no_ray p q hh hj.le hn hm h (Nat.coprime_div_gcd_div_gcd hd) hl ht
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [←mul_assoc,←mul_assoc,h₁,h₂,mul_comm]

end A211384ABC.Twisted
