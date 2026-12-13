import A211384ABCPhiLower

/-!
# Rigidity for complementary divisors of a fourth-power quotient

If K and N are at least X and both are 1 modulo Y=X−1,
the two multipliers of Y agree. A nonzero difference makes the
scaled factors close and bounds their common divisor.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


variable {K N X Y t s U V i j : ℕ}

theorem close_factors (hx : 1<X) (hk : X≤K) (hn : X≤N)
    (hi : 0< i) (hj : 0<j) (hm : 20*L (radical (K*N))≤11*L X)
    (ht : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (h₁ : 20*L i ≤ L X) (h₂ : 20*L j ≤ L X)
    (h₃ : 25*L (i*K-j*N)≤2*L X) : i*K≤ j*N := by
  by_contra! h
  have hd := Nat.sub_pos_of_lt h
  have hx₀ : 0<X := by omega
  have hk₀ : 0<K := by omega
  have hn₀ : 0<N := by omega
  have h₄ := lmono hx₀ (hk.trans (Nat.le_mul_of_pos_left K hi))
  have h₅ := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul K N id
  change radical (K.gcd N)*radical (K*N)=radical K*radical N at h₅
  have h₆ := congrArg L h₅
  have hg := Nat.gcd_pos_of_pos_left N hk₀
  rw [lmul (rad_pos hg) (rad_pos (Nat.mul_pos hk₀ hn₀)),lmul (rad_pos hk₀) (rad_pos hn₀)] at h₆
  have h₇ := lmono hg (Nat.le_of_dvd hd (Nat.dvd_sub
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left K N) i)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right K N) j)))
  exact too_close (Nat.mul_pos hj hn₀) (Nat.mul_pos hi hk₀) hd (by omega) ht h₄ h₃
    (by linarith only [rad_mul hi hk₀,rad_mul hj hn₀,rad_le hi,rad_le hj,rad_le hg,
      h₁,h₂,h₃,h₆,h₇,hm,lpos hx])

theorem same_factor (hx : X=Y+1) (hx₀ : 5≤X) (hk : X≤K) (hn : X≤N)
    (hk' : K=t*Y+1) (hn' : N=s*Y+1)
    (hl : 1000*L 2≤L X) (ht : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (hm : 20*L (radical (K*N))≤11*L X) (hs : 33*L (K*N)≤67*L X) :
    t=s ∧ 26*L t≤L X := by
  have hx₁ : 0<X := by omega
  have hy : 0<Y := by omega
  have ht₀ : 0<t := Nat.pos_of_mul_pos_right (show 0<t*Y by omega)
  have hs₀ : 0<s := Nat.pos_of_mul_pos_right (show 0<s*Y by omega)
  have hk₀ : 0<K := by omega
  have hn₀ : 0<N := by omega
  have h₀ := lmono hx₁ (show X≤2*Y by omega)
  have h₁ := lmono (Nat.mul_pos ht₀ hy) (show t*Y≤K by omega)
  have h₂ := lmono (Nat.mul_pos hs₀ hy) (show s*Y≤N by omega)
  rw [lmul (by decide) hy] at h₀
  rw [lmul ht₀ hy] at h₁
  rw [lmul hs₀ hy] at h₂
  rw [lmul hk₀ hn₀] at hs
  have h₃ := lpos (show 1<X by omega)
  have h₄ : 26*L t≤L X := by linarith only [hl,h₀,h₁,h₃,hs,lmono hx₁ hn]
  have h₅ : 26*L s≤L X := by linarith only [hl,h₀,h₂,h₃,hs,lmono hx₁ hk]
  have h₆ : s*K+t=t*N+s := by rw [hk',hn'];ring
  refine ⟨?_,h₄⟩
  rcases lt_trichotomy t s with h|h|h
  · have h₇ := lmono (show 0<s*K-t*N by omega) (show s*K-t*N≤ s by omega)
    have := close_factors (by omega) hk hn hs₀ ht₀ hm ht
      (by linarith only [h₅,h₃]) (by linarith only [h₄,h₃]) (by linarith only [h₇,h₅,h₃])
    omega
  · exact h
  have h₇ := lmono (show 0<t*N-s*K by omega) (show t*N-s*K≤t by omega)
  rw [mul_comm K N] at hm
  have := close_factors (by omega) hn hk ht₀ hs₀ hm ht
    (by linarith only [h₄,h₃]) (by linarith only [h₅,h₃]) (by linarith only [h₇,h₄,h₃])
  omega

#print axioms same_factor
end A211384Bridge.Phi
