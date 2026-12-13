import A211384ABCCubic

/-!
# Effective height estimates for an auxiliary cubic

At scales V ≤ 2HK³, if an auxiliary equation has size ≍ Kⁿ
and outside factors at most C/K² times a controlled factor M,
then the product of the fresh simple primes exceeds K^(7/8).
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 1500000


theorem mass_supported {A B C J V M D k : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2) (ha : 0 < A) (hb : 0 < B)
    (hv : 0 < V) (hm : 0 < M) (hd : 0 < D)
    (he : A+B=C) (hg : A.gcd B ≤ J)
    (hf : A*B*C ∣ (M*V*D)^k) (ht : (heightThreshold η : ℝ) ≤ L C - L J) :
    (1-η)*(L C - L J) < L M + L D + (L V + L (mass V 1 1))/2 := by
  have h := abc_cubic hη hη' ha hb (Nat.mul_pos (Nat.mul_pos hm hv) hd)
    (by decide : 0 < 1) (by decide : 0 < 1) he hg (k:=k) (by simpa using hf) ht
  have hs := mass_estimate (A:=V) (B:=1) (X:=1) (Y:=1) hv (by decide) (by simp) 1
  have h₀ : L (radical 1) = 0 := by simp [radical,L]
  rw [gain,mul_one,mul_one,h₀] at hs
  norm_num at hs
  have hlo : L 1 = 0 := by simp [L]
  linarith only [h,hs,hlo,rad_mul (Nat.mul_pos hm hv) hd,rad_mul hm hv,rad_le hm,rad_le hd]

theorem cubic_explicit {A B C M N n K H V P Q X Y : ℕ}
    (hk : 4 ≤ K) (hh : 2 ≤ H) (hv : V ≤ 2*H*K^3)
    (hx : X = Y+1) (hy : 0 < Y) (he : V = X*H+1)
    (hp : P = X*(Y*H+1)) (hq : Q = Y*V)
    (ha : 0<A) (hb : 0<B) (hc : A+B=C) (hg : A.gcd B ≤ M)
    (hf : A*B*C ∣ (M*V*N)^n) (hm : 0<M) (hd : 0<N)
    (hn : 3≤n) (hn' : n≤32*H^2) (hu : C≤M*K^n) (hl : K^n≤C) (hj : N*K^2≤C)
    (hm' : M^128 ≤ K) (hh' : H^128 ≤ K)
    (ht : (heightThreshold (1/(1024*H^2)) : ℝ) ≤ L K) :
    K^7 < mass (P*Q) (X*Y) 1 ^ 8 ∧ P < mass (P*Q) (X*Y) 1 ^ 7 := by
  let η : ℝ := 1/(1024*H^2)
  have hk₀ : 0 < K := by omega
  have hh₀ : 0 < H := by omega
  have hc₀ : 0 < C := by omega
  have hv₀ : 0 < V := by omega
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
  have h₉ := mass_v_le hx hy hh he hp hq
  have h₁₀ : 7*L K < 8*L (mass (P*Q) (X*Y) 1) := by
    linarith only [h₁,h₂,h₅,h₆,h₇,h₈,h₉]
  have h₁₁ : P ≤ V^2 := by
    rw [sq,hp,he]
    apply Nat.mul_le_mul
    · exact (Nat.le_mul_of_pos_right X hh₀).trans (Nat.le_succ _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right H (by omega)) _
  constructor
  · by_contra! h
    have hi := lmono (pow_pos (mass_pos ..) 8) h
    rw [lpow,lpow] at hi
    norm_num at hi
    linarith only [hi,h₁₀]
  by_contra! h
  have hi := lmono (pow_pos (mass_pos ..) 7) (h.trans h₁₁)
  rw [lpow,lpow] at hi
  norm_num at hi
  linarith only [hi,h₁₀,hk',h₂,h₇]

def cubicCost (H : ℕ) := (10*H)^(100*H^2)

theorem cubic_triple {K H V P Q X Y : ℕ}
    (hk : 4 ≤ K) (hh : 2 ≤ H) (hv : V ≤ 2*H*K^3)
    (hx : X = Y+1) (hy : 0 < Y) (he : V = X*H+1)
    (hp : P = X*(Y*H+1)) (hq : Q = Y*V)
    (h : ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ (M*V*N)^n ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤32*H^2 ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤cubicCost H)
    (hl : (cubicCost H)^128 ≤ K)
    (ht : (heightThreshold (1/(1024*H^2)) : ℝ) ≤ L K) :
    K^7 < mass (P*Q) (X*Y) 1 ^ 8 ∧ P < mass (P*Q) (X*Y) 1 ^ 7 := by
  obtain ⟨A,B,C,M,N,n,ha,hb,hc,hg,hf,hm,hd,hn,hn',hu,hl',hj,hm'⟩ := h
  have hh' : H ≤ cubicCost H := by
    apply (show H ≤ 10*H by omega).trans
    have hh₀ : 0 < H := by omega
    exact Nat.le_self_pow (by positivity) _
  exact cubic_explicit hk hh hv hx hy he hp hq ha hb hc hg hf hm hd hn hn' hu hl' hj
    ((Nat.pow_le_pow_left hm' 128).trans hl) ((Nat.pow_le_pow_left hh' 128).trans hl) ht

end A211384ABC

#print axioms A211384ABC.cubic_triple
