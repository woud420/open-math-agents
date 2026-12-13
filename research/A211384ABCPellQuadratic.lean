import A211384ABCHeight
import A211384BoxCubic

/-!
# Simple-prime mass on a cubic divisor

In an auxiliary triple of height comparable to Kⁿ, suppose all but
a factor N with NK² ≤ C is supported on a cubic divisor and fixed
coefficients. Applying effective abc to this triple gives a lower
bound for the product of the primes occurring once in the divisor.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 1800000

theorem plus_explicit {A B C M N n k K H V : ℕ}
    (hk : 4 ≤ K) (hh : 2 ≤ H) (hv : V ≤ 2*H*K^3)
    (hv₀ : 0<V)
    (ha : 0<A) (hb : 0<B) (hc : A+B=C) (hg : A.gcd B ≤ M)
    (hf : A*B*C ∣ (M*V*N)^k) (hm : 0<M) (hd : 0<N)
    (hn : 3≤n) (hn' : n≤32*H^2) (hu : C≤M*K^n) (hl : K^n≤C) (hj : N*K^2≤C)
    (hm' : M^128 ≤ K) (hh' : H^128 ≤ K)
    (ht : (heightThreshold (1/(1024*H^2)) : ℝ) ≤ L K) :
    K^7 < mass V 1 1 ^ 8 := by
  let η : ℝ := 1/(1024*H^2)
  have hk₀ : 0 < K := by omega
  have hh₀ : 0 < H := by omega
  have hc₀ : 0 < C := by omega
  have hk' := lpos (show 1 < K by omega)
  have hh₂ : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hh₃ : (4:ℝ) ≤ (H:ℝ)^2 := by nlinarith
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/2 := by
    unfold η
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h₁ := lmono (pow_pos hm 128) hm'
  have h₂ := lmono (pow_pos hh₀ 128) hh'
  rw [lpow] at h₁ h₂
  norm_num at h₁ h₂
  have h₃ : 3*L K ≤ L C := by
    have h := lmono (pow_pos hk₀ 3)
      ((Nat.pow_le_pow_right hk₀ hn).trans hl)
    rw [lpow] at h
    norm_num at h
    exact h
  have h₄ : L C - L M ≤ (32*H^2:ℝ)*L K := by
    have h := lmono hc₀ (hu.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hk₀ hn')))
    rw [lmul hm (pow_pos hk₀ _),lpow,Nat.cast_mul,Nat.cast_pow] at h
    norm_num at h
    linarith
  have h₅ : η*(L C - L M) ≤ L K/32 := by
    apply (mul_le_mul_of_nonneg_left h₄ hη.le).trans
    unfold η
    apply le_of_eq
    field_simp
    norm_num
  have h₆ := lmono (Nat.mul_pos hd (pow_pos hk₀ 2)) hj
  rw [lmul hd (pow_pos hk₀ _),lpow] at h₆
  norm_num at h₆
  have h₇ : L V ≤ 3*L K + 2*L H := by
    have h := lmono hv₀ hv
    rw [lmul (Nat.mul_pos (by decide) hh₀) (pow_pos hk₀ _),lmul (by decide) hh₀,lpow] at h
    norm_num at h
    linarith only [h,lmono (by decide : 0 < 2) hh]
  have h₈ := mass_supported hη hη' ha hb hv₀ hm hd hc hg hf
    (ht.trans (by linarith only [h₃,h₁,hk']))
  have h₉ := lpos (show 1<H by omega)
  have h₁₀ : 7*L K < 8*L (mass V 1 1) := by
    linarith only [h₁,h₂,h₅,h₆,h₇,h₈,h₉]
  by_contra! h
  have hi := lmono (pow_pos (mass_pos ..) 8) h
  rw [lpow,lpow] at hi
  norm_num at hi
  linarith only [hi,h₁₀]

end A211384ABC

#print axioms A211384ABC.plus_explicit
