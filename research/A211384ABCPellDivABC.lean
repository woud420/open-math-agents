import A211384ABCHessian
import A211384ABCCubic
import A211384ABCDifference

/-!
# Two radical lower bounds

For a binary cubic on a primitive pair of height close to H^(1/2),
the Hessian identity forces a large radical. For a linear form,
use the accompanying binary quadratic in a Pell identity.
-/

namespace A211384ABC.DivGap
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2300000
set_option exponentiation.threshold 120000000

variable {a b c u v : ℤ} {H M T F : ℕ}

theorem cubic_abc (hm : 100≤M) (hm' : M^100000≤H)
    (ht : 0<T) (ht' : T^2≤M*H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (ha : a≠0) (hΔ : 4*b^3+27*a*c^2≠0) (hg : IsCoprime u v)
    (ha' : a.natAbs≤M) (hb' : b.natAbs≤M) (hc' : c.natAbs≤M)
    (hu : u.natAbs≤T) (hv : v.natAbs≤T)
    (he : F=(a*u^3+b*u*v^2+c*v^3).natAbs)
    (hf : H^3≤M*F^2) :
    5*L (radical F)>L F := by
  have hm₀ : 0<M := by omega
  have hh : 0<H := (pow_pos hm₀ _).trans_le hm'
  have hf₀ : 0<F := by
    by_contra! h
    rw [show F=0 by omega] at hf
    simp at hf
    omega
  have h₀ := lmono (pow_pos hm₀ _) hm'
  have h₁ := lmono (pow_pos ht _) ht'
  have h₂ := lmono (pow_pos hh _) hf
  rw [lpow] at h₀
  rw [lpow,lmul hm₀ hh] at h₁
  rw [lpow,lmul hm₀ (by positivity),lpow] at h₂
  norm_num at h₀ h₁ h₂
  have hp := lpos (show 1<M by omega)
  have h₃ : M^100<F := by
    by_contra! h
    have h₄ := lmono hf₀ h
    rw [lpow] at h₄
    norm_num at h₄
    linarith only [h₀,h₂,hp,h₄]
  obtain ⟨A,B,C,N,ha₀,hb₀,hn,heq,hg',hd,hn',hf'⟩ :=
    Hessian.triple ha hΔ hg hm ht ha' hb' hc' hu hv (he ▸ h₃)
  rw [←he] at hd hf'
  have h₄ := lmono hn hn'
  have h₅ := lmono (pow_pos hf₀ _) hf'
  rw [lmul (by positivity) (by positivity),lpow,lpow] at h₄
  rw [lpow] at h₅
  norm_num at h₄ h₅
  have h₆ : (heightThreshold (1/1000) : ℝ) ≤ L C-L (M^100) := by
    rw [lpow]
    norm_num
    linarith only [h₀,h₂,hp,h₅,hη]
  have h₇ : A*B*C ∣ 1*(N*F)^3*1 := by
    rw [one_mul,mul_one,mul_pow]
    exact hd.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by decide)))
  have h₈ := abc_cubic (by norm_num) (by norm_num) ha₀ hb₀ (Nat.mul_pos hn hf₀)
    (by decide : 0<(1:ℕ)) (by decide : 0<(1:ℕ)) heq hg' h₇ h₆
  rw [lpow,show L 1=0 by simp [L]] at h₈
  norm_num at h₈
  linarith only [h₀,h₁,h₂,hp,h₄,h₅,h₈,rad_mul hn hf₀,rad_le hn]

private theorem pell_nat {A B C Y : ℕ}
    (hm : 100≤M) (hm' : M^100000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hA : 0<A) (hB : 0<B) (hY : 0<Y)
    (ha : A≤M^8) (hb : B≤M^8) (hy : H≤M^40*Y^2)
    (he : A*Y^2+B=C^2 ∨ C^2+B=A*Y^2) :
    4*L (radical Y)>3*L Y := by
  have hm₀ : 0<M := by omega
  have hh : 0<H := (pow_pos hm₀ _).trans_le hm'
  have h₀ := lmono (pow_pos hm₀ _) hm'
  have h₁ := lmono hA ha
  have h₂ := lmono hB hb
  have h₃ := lmono hh hy
  rw [lpow] at h₀ h₁ h₂
  rw [lmul (by positivity) (by positivity),lpow,lpow] at h₃
  norm_num at h₀ h₁ h₂ h₃
  have hp := lpos (show 1<M by omega)
  have h₄ := lmul hA (pow_pos hY 2)
  rw [lpow] at h₄
  norm_num at h₄
  have h₅ : 0≤L A := Real.log_nonneg (by exact_mod_cast hA)
  have h₆ : B<A*Y^2 := by
    by_contra! h
    linarith only [h₀,h₂,h₃,h₄,hp,h₅,lmono (Nat.mul_pos hA (pow_pos hY 2)) h]
  have hC : 0<C := by
    by_contra! h
    rw [show C=0 by omega] at he
    norm_num at he
    omega
  have h₇ := rad_mul hA (pow_pos hY 2)
  rw [rad_pow Y (by decide)] at h₇
  have h₈ : (heightThreshold (1/1000):ℝ) ≤ L (A*Y^2)-L B := by
    linarith only [h₀,h₂,h₃,h₄,hp,h₅,hη]
  rcases he with he|he
  · have h₉ := lmono (Nat.mul_pos hA (pow_pos hY 2)) (show A*Y^2≤C^2 by omega)
    have h := difference (by norm_num : (0:ℝ)<1/1000) (by norm_num) (by positivity)
      hB he (by linarith only [h₈,h₉])
    rw [lpow,rad_pow C (by decide)] at h
    rw [lpow] at h₉
    norm_num at h h₉
    linarith only [h₀,h₁,h₂,h₃,h₄,hp,h₅,h₇,h₉,h,rad_le hA,rad_le hC]
  have h₉ := lmono (pow_pos hC 2) (show C^2≤A*Y^2 by omega)
  have h := difference (by norm_num) (by norm_num) (by positivity) hB he h₈
  rw [rad_pow C (by decide)] at h
  rw [lpow] at h₉
  norm_num at h h₉
  linarith only [h₀,h₁,h₂,h₃,h₄,hp,h₅,h₇,h₉,h,rad_le hA,rad_le hC]


theorem pell_abc {A B C Y : ℤ}
    (hm : 100≤M) (hm' : M^100000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hB : B≠0) (hY : Y≠0)
    (ha : A.natAbs≤M^8) (hb : B.natAbs≤M^8) (hy : H≤M^40*Y.natAbs^2)
    (he : C^2=A*Y^2+B) (ha' : A≠0) :
    4*L (radical Y.natAbs)>3*L Y.natAbs := by
  have hm₀ : 0<M := by omega
  have hh : 0<H := (pow_pos hm₀ _).trans_le hm'
  have h₀ : B.natAbs<Y.natAbs^2 := by
    by_contra! h
    have h₁ := hy.trans (Nat.mul_le_mul_left _ (h.trans hb))
    rw [←pow_add] at h₁
    exact (Nat.pow_lt_pow_right (show 1<M by omega) (by decide : 40+8<100000)).not_ge (hm'.trans h₁)
  have h₁ : |B|<Y^2 := by
    rw [←sq_abs Y,←Int.natCast_natAbs,←Int.natCast_natAbs]
    exact_mod_cast h₀
  have hA : 0<A := by
    by_contra! h
    have h₂ : A≤ -1 := by omega
    nlinarith only [he,mul_le_mul_of_nonneg_right h₂ (sq_nonneg Y),le_abs_self B,h₁,sq_nonneg C]
  apply pell_nat (C:=C.natAbs) hm hm' hη (Int.natAbs_pos.mpr ha') (Int.natAbs_pos.mpr hB)
    (Int.natAbs_pos.mpr hY) ha hb hy
  have hc : ((C.natAbs:ℤ))^2=C^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hy' : ((Y.natAbs:ℤ))^2=Y^2 := by rw [Int.natCast_natAbs,sq_abs]
  have he' : (C.natAbs:ℤ)^2=(A.natAbs:ℤ)*(Y.natAbs:ℤ)^2+B := by
    rw [hc,hy',Int.natCast_natAbs,abs_of_pos hA,he]
  rcases lt_or_gt_of_ne hB with h|h
  · right
    have h₂ : (C.natAbs:ℤ)^2+B.natAbs=(A.natAbs:ℤ)*(Y.natAbs:ℤ)^2 := by
      rw [he',Int.natCast_natAbs B,abs_of_neg h]; ring
    exact_mod_cast h₂
  left
  have h₂ : (A.natAbs:ℤ)*(Y.natAbs:ℤ)^2+B.natAbs=(C.natAbs:ℤ)^2 := by
    rw [he',Int.natCast_natAbs B,abs_of_pos h]
  exact_mod_cast h₂

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.cubic_abc
#print axioms A211384ABC.DivGap.pell_abc
