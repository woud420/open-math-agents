import A211384ABCPhiRatio

/-!
# A quadratic obstruction in the right square case

For XU=Y(tX−1)²+1 the quadratic for U has discriminant t³(t−4).
Completing the square leaves a gap t(t−4) between 4U and a
square. If U has small radical, abc forces t=4.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

variable {X Y U V t b D : ℕ}

theorem quadratic (hx : X=Y+1) (hx₀ : 5≤X) (ht : 1<t)
    (hb : b+1=t*X) (he : X*U=Y*b^2+1) :
    ∃ z, X≤z ∧ z^2+4*t=4*U+t^2 := by
  have hz₁ : t+2+X≤2*t*X := by nlinarith
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show t+2≤2*t*X by omega)
  have h₀ : X*b^2+1=Y*b^2+1+b^2 := by rw [hx];ring
  have h₁ : U+t^2*X=b^2+2*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<X by omega)
    nlinarith only [he,h₀,congrArg (·^2) hb,hb]
  refine ⟨z,by omega,?_⟩
  have h₂ : z+t=2*b := by nlinarith only [hb,hz]
  nlinarith only [h₁,congrArg (·^2) h₂,congrArg (t*·) hz]

theorem four_of_gap {z : ℕ} (hx₀ : 5≤X) (ht : 0<t) (hu : 0<U)
    (hz : X≤z) (hz' : z^2+4*t=4*U+t^2)
    (h₀ : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (h₁ : 20*L (radical U) ≤ 11*L X)
    (h₂ : 26*L t ≤ L X) (h₃ : 1000*L 2≤L X) : t=4 := by
  have hz₀ : 0<z := by omega
  have hx₁ := lpos (show 1<X by omega)
  have h₄ := lmono (show 0<X by omega) hz
  have h₅ := lmul (show 0<2 by decide) (show 0<2 by decide)
  norm_num at h₅
  have h₆ := rad_mul (show 0<4 by decide) hu
  have h₇ := rad_le (show 0<4 by decide)
  have h₈ := rad_le hz₀
  have hr : L (radical (z^2))≤L z := by rw [rad_pow _ (by decide)]; exact h₈
  have h₉ : L (z^2)=2*L z := by rw [lpow];norm_num
  rcases lt_trichotomy (4*t) (t^2) with h|h|h
  · have hd : 0<t^2-4*t := by omega
    have hd' := lmono hd (Nat.sub_le (t^2) (4*t))
    rw [lpow] at hd'
    norm_num at hd'
    have hf := difference (by norm_num : (0:ℝ)<1/1000) (by norm_num)
      (Nat.mul_pos (show 0<4 by decide) hu) hd
      (show 4*U+(t^2-4*t)=z^2 by omega) (by linarith only [h₀,h₄,h₉,hd',h₂,hx₁])
    exfalso
    linarith only [hf,h₉,h₄,hd',hr,h₆,h₇,h₅,h₁,h₂,h₃,hx₁]
  · rw [sq] at h; exact (Nat.eq_of_mul_eq_mul_right ht h).symm
  have hd : 0<4*t-t^2 := by omega
  have hd' := lmono hd (Nat.sub_le (4*t) (t^2))
  rw [lmul (by decide) ht] at hd'
  have hh := lmono (pow_pos hz₀ 2) (show z^2≤4*U by omega)
  have hf := difference (by norm_num : (0:ℝ)<1/1000) (by norm_num)
    (pow_pos hz₀ 2) hd
    (show z^2+(4*t-t^2)=4*U by omega)
    (by linarith only [h₀,h₄,h₉,hd',h₂,h₃,h₅,hh,hx₁])
  exfalso
  linarith only [hf,h₉,h₄,hd',hr,h₆,h₇,h₅,h₁,h₂,h₃,hx₁,hh]

theorem forced_four (hx : X=Y+1) (hx₀ : 5≤X) (ht : 1<t)
    (hb : b+1=t*X) (he : X*U=Y*b^2+1) (hu : 0<U)
    (h₀ : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (h₁ : 20*L (radical U) ≤ 11*L X)
    (h₂ : 26*L t ≤ L X) (h₃ : 1000*L 2≤L X) : t=4 := by
  obtain ⟨z,hz,hz'⟩ := quadratic hx hx₀ ht hb he
  exact four_of_gap hx₀ (by omega) hu hz hz' h₀ h₁ h₂ h₃

#print axioms forced_four
end A211384Bridge.Phi
