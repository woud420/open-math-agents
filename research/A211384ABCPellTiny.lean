import A211384ABCPellCriticalTight
import A211384ABCPellTinyHeight

/-!
# A lower bound on the first half-index quotient

Write Y=KF, X=Y+1, E=F+1 and ER=HK²−K(H+1).
If the multiplicity-five mass is small, R^1600 > H.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 30000000

private theorem tiny_geometry {K R H X Y E F : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (he : E=F+1) (hy' : Y=K*F)
    (hk : 2≤K) (hh : 1<H) (hr : E*R+K*(H+1)=H*K^2) :
    X*R≤H*K^3 ∧ H*K^3≤8*X*R := by
  have hF : 0<F := Nat.pos_of_mul_pos_left (show 0<K*F by omega)
  have h₀ : X≤K*E := by rw [he,mul_add,mul_one]; omega
  have h₁ : K*E≤2*X := by
    have := Nat.le_mul_of_pos_right K hF
    rw [he,mul_add,mul_one]
    omega
  have h₂ : 4*(H+1)≤3*H*K := by nlinarith
  have h₃ : H*K^2≤4*E*R := by
    nlinarith only [hr,Nat.mul_le_mul_left K h₂]
  constructor
  · calc
      _ ≤ K*E*R := Nat.mul_le_mul_right _ h₀
      _ = K*(E*R) := by ring
      _ ≤ K*(H*K^2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  calc
    _ = K*(H*K^2) := by ring
    _ ≤ K*(4*E*R) := Nat.mul_le_mul_left _ h₃
    _ = 4*(K*E)*R := by ring
    _ ≤ 4*(2*X)*R := by gcongr
    _ = _ := by ring

private theorem tiny_scale {D H K R X d : ℕ}
    (hX : 0<X) (hk : 2≤K) (hh : 1<H) (hr : 0<R)
    (hd : 0<D) (hd' : D^100000<H)
    (hl : 50000000*L 2≤L X)
    (h₁ : 29999*L H<10000*L X) (h₂ : 10000*L X<30001*L H)
    (h₃ : X*R≤H*K^3) (h₄ : H*K^3≤8*X*R)
    (hR : R^1600≤H) (hd₀ : (d^8)^1600≤H) :
    ∃ N : ℕ, 2^32≤N ∧ R≤N ∧ D≤N ∧ d^8≤N ∧ N^2<K ∧ 16*K≤H ∧
      N^500*H<K^2 ∧ K^3≤N^3*H^2 := by
  have hH : 0<H := by omega
  have hK : 0<K := by omega
  have h₅ := lmono (Nat.mul_pos hX hr) h₃
  have h₆ := lmono (Nat.mul_pos hH (pow_pos hK 3)) h₄
  have h₇ := lmono (pow_pos hr 1600) hR
  have h₈ := lmono (pow_pos hd 100000) hd'.le
  rw [lmul hX hr,lmul hH (by positivity),lpow] at h₅
  rw [lmul hH (by positivity),lpow,lmul (by positivity) hr,lmul (by decide) hX,
    show (8:ℕ)=2^3 by decide,lpow] at h₆
  rw [lpow] at h₇ h₈
  norm_num at h₅ h₆ h₇ h₈
  have h₉ : 0≤L R := by simpa [L] using lmono (by decide : 0<(1:ℕ)) hr
  have h₁₀ : 0≤L D := by simpa [L] using lmono (by decide : 0<(1:ℕ)) hd
  have hp := lpos (by decide : 1<(2:ℕ))
  let T := X/H^3+1
  let N := max (2^32) (max R (max D (max T (d^8))))
  have hn₀ : 2^32≤N := le_max_left _ _
  have hn : 0<N := lt_of_lt_of_le (by decide) hn₀
  have hnr : R≤N := (le_max_left ..).trans (le_max_right ..)
  have hnd : D≤N := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hnt : T≤N := by unfold N;omega
  have hnd₀ : d^8≤N := by unfold N;omega
  have ht : 1600*L T≤L H := by
    by_cases h : X/H^3=0
    · simpa [T,h,L] using (lpos hh).le
    have ht' : T*H^3≤2*X := by
      apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X (H^3)))
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (show X/H^3+1≤2*(X/H^3) by omega)
    have h₁₁ := lmono (Nat.mul_pos (by unfold T; positivity) (pow_pos hH 3)) ht'
    rw [lmul (by unfold T; positivity) (by positivity),lmul (by decide) hX,lpow] at h₁₁
    norm_num at h₁₁
    linarith only [h₁₁,h₂,hl,hp]
  have hN : 1600*L N≤L H := by
    have hn' : N=2^32 ∨ N=R ∨ N=D ∨ N=T ∨ N=d^8 := by unfold N; omega
    rcases hn' with h|h|h|h|h <;> rw [h]
    · rw [lpow]
      norm_num
      linarith only [h₂,hl,hp]
    · exact h₇
    · linarith only [h₈,h₁₀]
    · exact ht
    by_cases hd : d=0
    · subst d;norm_num at h;omega
    have h := lmono (pow_pos (pow_pos (show 0<d by omega) 8) 1600) hd₀
    rw [lpow] at h
    norm_num at h
    exact h
  refine ⟨N,hn₀,hnr,hnd,hnd₀,?_,?_,?_,?_⟩
  · by_contra! h
    have h₁₁ := lmono hK h
    rw [lpow] at h₁₁
    norm_num at h₁₁
    linarith only [h₁₁,hN,h₁,h₅,h₉,h₂,hl,hp]
  · by_contra! h
    have h₁₁ := lmono hH h.le
    rw [show (16:ℕ)=2^4 by decide,lmul (by positivity) hK,lpow] at h₁₁
    norm_num at h₁₁
    linarith only [h₁₁,h₆,h₇,h₂,hl,hp]
  · by_contra! h
    have h₁₁ := lmono (pow_pos hK 2) h
    rw [lmul (by positivity) hH,lpow,lpow] at h₁₁
    norm_num at h₁₁
    linarith only [h₁₁,hN,h₁,h₅,h₉,h₂,hl,hp]
  have h₁₁ : X≤T*H^3 := (Nat.lt_mul_div_succ X (pow_pos hH 3)).le.trans (by rw [mul_comm])
  apply Nat.le_of_mul_le_mul_left _ hH
  calc
    _ ≤ 8*X*R := h₄
    _ ≤ N*(T*H^3)*R := by gcongr; omega
    _ ≤ N*(N*H^3)*N := by gcongr
    _ = H*(N^3*H^2) := by ring

theorem tiny_shift {A B X Y H K R d : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000000) : ℝ) ≤ L X) (hl : 50000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000000)
    (hk : 2≤K) (hr : 0<R)
    (her : (X:ℤ)*R=K^3*H-K^2*(H+1)+(1-(K:ℤ))*R)
    (h₃ : X*R≤H*K^3) (h₄ : H*K^3≤8*X*R)
    (hd : (d^8)^1600≤H)
    (hp : (K:ℤ)+d ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1))) :
    H<R^1600 ∧ H^4001<K^6000 ∧ X^6668<K^30000 := by
  obtain ⟨D,hD,hD',hmod,h₁,h₂⟩ := tight_modulus hx hy hh ha hb ht hl hm
  have hH : 0<H := by omega
  have hX : 0<X := by omega
  have hK : 0<K := by omega
  have hR : H<R^1600 := by
    by_contra! h
    obtain ⟨N,hn,hNR,hND,hNd,hNK,hKH,h₅,h₆⟩ :=
      tiny_scale hX hk hh hr hD hD' hl h₁ h₂ h₃ h₄ h hd
    have h₇ : (H:ℤ)^2-1 ∣ D*((H:ℤ)*(X+Y)+1) := by
      rw [←show ((H^2-1:ℕ):ℤ)=H^2-1 by
        rw [Nat.cast_sub ((one_lt_pow₀ hh (by decide : 2≠0)).le)]
        push_cast
        rfl]
      exact_mod_cast hmod
    exact Tiny.impossible_shift (N:=N) (R:=R) (D:=D) (K:=K) (d:=d) (H:=H)
      (X:=X) (Y:=Y)
      (by exact_mod_cast hn) (by omega) (by omega) (by omega) (by omega)
      (by exact_mod_cast hNK) (by exact_mod_cast hKH) (by exact_mod_cast h₅)
      (by exact_mod_cast h₆) (by omega) (by exact_mod_cast hNd) (by exact_mod_cast hx) her h₇ hp
  have h₅ := lmono (Nat.mul_pos hX hr) h₃
  have h₆ := lmono hH hR.le
  rw [lmul hX hr,lmul hH (by positivity),lpow] at h₅
  rw [lpow] at h₆
  norm_num at h₅ h₆
  refine ⟨hR,?_,?_⟩
  · by_contra! h
    have h₇ := lmono (pow_pos hK 6000) h
    rw [lpow,lpow] at h₇
    norm_num at h₇
    linarith only [h₁,h₅,h₆,h₇,lpos hh]
  by_contra! h
  have h₇ := lmono (pow_pos hK 30000) h
  rw [lpow,lpow] at h₇
  norm_num at h₇
  linarith only [h₁,h₅,h₆,h₇,lpos hh]

theorem tiny {A B X Y E F H K R d : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000000) : ℝ) ≤ L X) (hl : 50000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000000)
    (he : E=F+1) (hy' : Y=K*F) (hk : 2≤K)
    (hr : 0<R) (her : E*R+K*(H+1)=H*K^2)
    (hd : d≤2)
    (hp : (K:ℤ)+d ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1))) :
    H<R^1600 ∧ H^4001<K^6000 ∧ X^6668<K^30000 := by
  by_cases h : H<2^12800
  · obtain ⟨_,_,_,_,_,hi⟩ := tight_modulus hx hy hh ha hb ht hl hm
    have h₀ := lmono (by omega : 0<H) h.le
    rw [lpow] at h₀
    norm_num at h₀
    linarith only [h₀,hi,hl,lpos (by decide : 1<(2:ℕ))]
  have h₀ : (d^8)^1600≤H := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_left hd _).trans (not_lt.mp h)
  obtain ⟨h₃,h₄⟩ := tiny_geometry hx hy he hy' hk hh her
  have h₁ : (X:ℤ)*R=K^3*H-K^2*(H+1)+(1-(K:ℤ))*R := by
    have h₁ : (X:ℤ)=K*F+1 := by rw [hy'] at hx; exact_mod_cast hx
    have h₂ : (E:ℤ)=F+1 := by exact_mod_cast he
    have h₅ : (E:ℤ)*R+K*(H+1)=H*K^2 := by exact_mod_cast her
    linear_combination R*h₁-K*R*h₂+K*h₅
  exact tiny_shift hx hy hh ha hb ht hl hm hk hr h₁ h₃ h₄ h₀ hp

end A211384ABC

#print axioms A211384ABC.tiny
