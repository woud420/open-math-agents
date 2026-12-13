import A211384CompositeOptions
import A211384WideABC

/-!
# A cofactor at the third cyclotomic index

Write B=YV=(XZ+1)(tX−1) with X=Y+1. For t>1 the product
(t−1)V splits into two linear forms in X with small coefficients.
If V has small radical these forms must be proportional.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8000

variable {X Y U V Z t b j N : ℕ}

theorem split (hx : X=Y+1) (hy : 0<Y) (ht : 1<t)
    (hb : b+1=t*X) (he : Y*V=(X*Z+1)*b) :
    ∃ j w, 0<j ∧ 0<w ∧ Y*j=(t-1)*(Z+1) ∧
      w+(t-1)=X*j ∧ (t-1)*V=w*b := by
  have h₀ : 1 ≡ X [MOD Y] := (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [hx];simp)
  have h₁ : t-1 ≡ b [MOD Y] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega),hb]
    simpa using h₀.mul_left t
  have h₂ : Z+1 ≡ X*Z+1 [MOD Y] := by simpa using (h₀.mul_right Z).add_right 1
  have hd : Y∣(t-1)*(Z+1) := Nat.modEq_zero_iff_dvd.mp ((h₁.mul h₂).trans
    (by rw [mul_comm,←he];exact (dvd_mul_right ..).modEq_zero_nat))
  have ht₀ : 0<t-1 := by omega
  obtain ⟨j,hj⟩ := hd
  have hj₀ : 0<j := Nat.pos_of_mul_pos_left (show 0<Y*j by rw [←hj];positivity)
  have h₃ : (t-1)*(X*Z+1)+Y*(t-1)=Y*(X*j) := by
    rw [hx] at *
    nlinarith only [hj,congrArg (Y*·) hj]
  have h₄ : Y*(t-1)<Y*(X*j) := by
    have h : 0<(t-1)*(X*Z+1) := by positivity
    omega
  have h₅ : t-1<X*j := Nat.lt_of_mul_lt_mul_left h₄
  let w := X*j-(t-1)
  have hw : w+(t-1)=X*j := by unfold w;omega
  have h₆ : (t-1)*(X*Z+1)=Y*w := by rw [←hw,mul_add Y] at h₃;omega
  refine ⟨j,w,hj₀,by omega,hj.symm,hw,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hy
  rw [mul_left_comm,he,←mul_assoc,h₆,mul_assoc]

theorem scale_rad {b w t j V : ℕ}
    (ht : 1<t) (hj : 0<j) (hb : 0<b) (hw : 0<w) (hv : 0<V)
    (he : (t-1)*V=w*b) :
    L (radical (j*b)) + L (radical (t*w)) ≤
      L j + L t + L t + L (radical V) + L (b.gcd w) := by
  have h₀ := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul b w id
  change radical (b.gcd w)*radical (b*w)=radical b*radical w at h₀
  rw [mul_comm b w,←he] at h₀
  have hg := Nat.gcd_pos_of_pos_left w hb
  have h₂ := congrArg L h₀
  rw [lmul (rad_pos hg) (rad_pos (Nat.mul_pos (by omega) hv)),lmul (rad_pos hb) (rad_pos hw)] at h₂
  have h₁ := rad_mul (show 0<t-1 by omega) hv
  have ht₀ : 0<t := by omega
  linarith only [rad_mul hj hb,rad_mul ht₀ hw,h₁,h₂,rad_le hg,rad_le hj,rad_le ht₀,
    rad_le (show 0<t-1 by omega),lmono (show 0<t-1 by omega) (Nat.sub_le t 1)]

end A211384Bridge.Phi
