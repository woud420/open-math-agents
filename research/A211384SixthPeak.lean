import A211384SixthShift

/-!
# Taylor estimate at an arbitrary bounded shift

The main terms in n log(E/W) and m log((mH+n)/(mH−n)) agree.
The difference has size O(T³/H³ + T/X), for 1≤n,m≤T.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2700000

private theorem log_one {x : ℝ} (hx : 0<x) (hu : x≤1/2) :
    |Real.log (1+x) - Real.log (1-x) - 2*x| ≤ 4*x^3 := by
  have hv : x<1 := by linarith
  have h₁ := Real.abs_log_sub_add_sum_range_le
    (show |x|<1 by rw [abs_of_pos hx];exact hv) 2
  have h₂ := Real.abs_log_sub_add_sum_range_le
    (show |-x|<1 by rw [abs_neg,abs_of_pos hx];exact hv) 2
  norm_num [Finset.sum_range_succ,abs_of_pos hx] at h₁ h₂
  have h₃ : x^3/(1-x) ≤ 2*x^3 := by
    apply (div_le_iff₀ (by linarith : 0<1-x)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0≤x^3)]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]


variable {H X D A B c f n m T : ℕ}

private theorem shift_peak (hn : 0<n) (hm : 0 < m) (hh : 2*n ≤ m*H) :
    |L (m*H+n)-L (m*H-n)-2*((n:ℝ)/(m*H))| ≤ 4*((n:ℝ)/(m*H))^3 := by
  have hh₀ : 0<H := Nat.pos_of_mul_pos_left (show 0 < m*H by omega)
  have h₀ : 0<(m:ℝ)*H := by exact_mod_cast (show 0 < m*H by omega)
  have h₁ : 0<(m:ℝ)*H-n := sub_pos.mpr (by exact_mod_cast (show n < m*H by omega))
  have h₂ : (n:ℝ)/(m*H)≤1/2 := by
    rw [div_le_div_iff₀ h₀ (by norm_num)]
    exact_mod_cast (show n*2≤1*(m*H) by omega)
  have h₃ := log_one (by positivity) h₂
  rw [show 1+(n:ℝ)/(m*H)=((m:ℝ)*H+n)/(m*H) by field_simp,
    show 1-(n:ℝ)/(m*H)=((m:ℝ)*H-n)/(m*H) by field_simp,
    Real.log_div (by positivity) h₀.ne',Real.log_div h₁.ne' h₀.ne',
    sub_sub_sub_cancel_right] at h₃
  unfold L
  rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_mul]
  exact h₃

theorem shift_log (p : Twisted H X D A B c f)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T) (hh : 2*T ≤ H) :
    |L ((A*c^6)^n*(m*H-n)^m)-L ((B*f^6)^n*(m*H+n)^m)| ≤
      10*(T:ℝ)^4 / min ((H:ℝ)^3) (X:ℝ) := by
  have hh₀ : 0<H := Nat.lt_trans Nat.zero_lt_one p.hh
  have ht₀ : 1≤(T:ℝ) := by exact_mod_cast hn.trans_le hn'
  have h₀ : 2*n ≤ m*H := (show 2*n≤H by omega).trans (Nat.le_mul_of_pos_left _ hm)
  have h₁ := shift_peak hn hm h₀
  have h₂ := p.log_ratio
  let R := min ((H:ℝ)^3) (X:ℝ)
  have hx : 0<X := Nat.lt_trans Nat.zero_lt_one p.pos.1
  have hr : 0<R := by unfold R; positivity
  have hr₁ : R≤(H:ℝ)^3 := min_le_left ..
  have hr₂ : R≤(X:ℝ) := min_le_right ..
  have h₃ : n*(2/(H:ℝ))=m*(2*((n:ℝ)/(m*H))) := by field_simp
  have h₄ : 4*((n:ℝ)/(m*H))^3 ≤ 4*T^3/R := by
    rw [div_pow,←mul_div_assoc]
    have ht : R≤((m:ℝ)*H)^3 := hr₁.trans (by
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_mul_of_pos_left H hm) 3)
    have hn₀ : (n:ℝ) ≤ T := by exact_mod_cast hn'
    gcongr
  have h₅ : 4/(H:ℝ)^3+2/(X:ℝ) ≤ 6/R := by
    apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) hr hr₁)
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hr hr₂)).trans
    rw [←add_div]
    norm_num
  rw [lmul (pow_pos p.factors.1 _) (pow_pos (show 0 < m*H-n by omega) _),
    lmul (pow_pos p.factors.2 _) (pow_pos (by positivity : 0 < m*H+n) _),
    lpow,lpow,lpow,lpow]
  rw [show n*L (A*c^6)+m*L (m*H-n)-(n*L (B*f^6)+m*L (m*H+n))=
       n*(L (A*c^6)-L (B*f^6)-2/(H:ℝ))-
       m*(L (m*H+n)-L (m*H-n)-2*((n:ℝ)/(m*H))) by linarith only [h₃]]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  have hn₀ : (n:ℝ) ≤ T := by exact_mod_cast hn'
  have hm₀ : (m:ℝ) ≤ T := by exact_mod_cast hm'
  have h₆ := h₁.trans h₄
  have h₇ := h₂.trans h₅
  calc
    _ ≤ T*(6/R)+T*(4*T^3/R) := by gcongr
    _ ≤ 10*(T:ℝ)^4/R := by
      field_simp
      nlinarith only [one_le_pow₀ ht₀ (n:=3)]

end A211384ABC.Twisted
