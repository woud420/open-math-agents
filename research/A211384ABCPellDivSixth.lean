import A211384ABCPellDivABC
import A211384ABCCubicSplit
import A211384ABCSixthRad

/-!
# A simultaneous sixth power and a binary cubic

The product of two binary cubics is a sixth power up to a small
factor. The first cubic cannot have small gcd with the second if
it has nonzero discriminant, or a linear factor of multiplicity
at most two whose value satisfies the linear radical estimate.
-/

namespace A211384ABC.DivGap
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective CubicSplit

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 120000000

variable {H M T F G R Z : ℕ} {u v a b c f g i j m n : ℤ}

theorem small_common (hm : 100≤M) (hm' : M^100000≤H)
    (ht : 0<T) (ht' : T^2≤M*H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (ha : a≠0) (hΔ : 4*b^3+27*a*c^2≠0) (hg : IsCoprime u v)
    (ha' : a.natAbs≤M) (hb' : b.natAbs≤M) (hc' : c.natAbs≤M)
    (hu : u.natAbs≤T) (hv : v.natAbs≤T)
    (he : F=(a*u^3+b*u*v^2+c*v^3).natAbs)
    (hf : H^3≤M*F^2) (hF : 0<F) (hG : 0<G)
    (hprod : F*G=R*Z^6) (hr : R≤M) (hcommon : Nat.gcd F G ≤ M^80) : False := by
  have hs : radical F ^ 6≤F*(R*Nat.gcd F G)^5 := SixthRad.cubic hF hG hprod
  have h₁ := cubic_abc hm hm' ht ht' hη ha hΔ hg ha' hb' hc' hu hv he hf
  have h₂ := lmono (pow_pos (rad_pos hF) _) (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul hr hcommon) 5)))
  have hm₀ : 0<M := by omega
  have hh : 0<H := (pow_pos hm₀ _).trans_le hm'
  have h₃ := lmono (pow_pos hm₀ _) hm'
  have h₄ := lmono (pow_pos hh _) hf
  rw [lpow,lmul hF (by positivity),lpow,lmul hm₀ (by positivity),lpow] at h₂
  rw [lpow] at h₃
  rw [lpow,lmul hm₀ (by positivity),lpow] at h₄
  norm_num at h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,lpos (show 1<M by omega)]

theorem linear_factor (hm : 100≤M) (hm' : M^100000≤H)
    (hco : IsCoprime u v)
    (ha : a.natAbs≤M) (hb : b.natAbs≤M) (hc : c.natAbs≤M)
    (ha' : a≠0)
    (hf : f.natAbs≤M) (hg : g.natAbs≤M) (hi : i.natAbs≤M) (hj : j.natAbs≤M)
    (hm₁ : m.natAbs≤M) (hn₁ : n.natAbs≤M) (hm₂ : m≠0) (hn₂ : n≠0)
    (he : F=(cubic a 0 b c u v).natAbs)
    (he' : G=(cubic f g i j u v).natAbs)
    (hF : 0<F) (hG : 0<G)
    (hprod : F*G=R*Z^6) (hr : R≤M)
    (hroot : cubic a 0 b c (-n) m=0)
    (hlin : let Y := (m*u+n*v).natAbs
            H≤M^40*Y^2 ∧ 4*L (radical Y)>3*L Y) : False := by
  subst F G
  have hm₀ : 0<M := by omega
  have hh : 0<H := (pow_pos hm₀ _).trans_le hm'
  let Y := (m*u+n*v).natAbs
  obtain ⟨hY,hY'⟩ := hlin
  have hy : 0<Y := by
    by_contra! h
    change H≤M^40*Y^2 at hY
    rw [show Y=0 by omega] at hY
    simp at hY
    omega
  have h₀ := Int.natAbs_pos.mp hy
  obtain ⟨d,J,_,hj₀,hj₁,hj₂,hj₃,_,hj₄⟩ := bound hco
    (Int.natAbs_pos.mp hF) h₀ hm ha (by simp) hb hc hm₁ hn₁
  obtain ⟨e,K,he₀,hk₀,hk₁,_,hk₂,_⟩ := bound hco
    (Int.natAbs_pos.mp hG) h₀ hm hf hg hi hj hm₁ hn₁
  have h₁ : radical Y^2≤J*J*K*R*Y := SixthRad.linear hy hF hG hprod (hj₂ hroot) hj₀
    (hj₃.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hj₄ rfl ha' hm₂ hn₂)))) hj₀
    (hk₂.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ he₀))) hk₀
  have h₂ := lmono (pow_pos (rad_pos hy) _) (h₁.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hj₁ hj₁) hk₁) hr)))
  have h₃ := lmono (pow_pos hm₀ _) hm'
  have h₄ := lmono hh hY
  rw [lpow,lmul (by positivity) hy,lmul (by positivity) hm₀,lmul (by positivity) (by positivity),
    lmul (by positivity) (by positivity),lpow] at h₂
  rw [lpow] at h₃
  rw [lmul (by positivity) (by positivity),lpow,lpow] at h₄
  norm_num at h₂ h₃ h₄
  change 4*L (radical Y)>3*L Y at hY'
  change L H≤40*L M+2*L Y at h₄
  linarith only [hY',h₂,h₃,h₄,lpos (show 1<M by omega)]

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.small_common
#print axioms A211384ABC.DivGap.linear_factor
