import A211384ABCPellCritical
import A211384ABCPellCurveBound

/-!
# Multiplicity at most five on both first stopping roots

For X=Y+1, Y=KF, E=F+1 suppose that
ER+K(H+1)=HK² with R=Hd² or R=Hd²+d(H+1).
At either root a small multiplicity-five mass would force H
into the critical range. There K/H and the residual D cannot
cover the norm of the auxiliary quadratic. No smallness
assumption is made on H.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2300000
set_option exponentiation.threshold 30000

private theorem ratio_bound {K E F X Y H d : ℕ}
    (hx : X=Y+1) (he : E=F+1) (hy : Y=K*F)
    (hk : 4≤K) (hh : 1<H) (hd : d≤2)
    (hr : E*(H*d^2+d*(H+1))+K*(H+1)=H*K^2) :
    K^3 ≤ 32*X := by
  have h₀ : 2*(H+1)≤H*K := by nlinarith
  have h₁ := Nat.mul_le_mul_left K h₀
  have h₂ : H*d^2+d*(H+1)≤7*H := by
    have hl := Nat.mul_le_mul_left H (Nat.pow_le_pow_left hd 2)
    nlinarith
  have h₃ : K^2≤14*E := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<H)
    nlinarith only [hr,h₁,Nat.mul_le_mul_left E h₂]
  have h₄ : 2≤E := by nlinarith
  have h₅ := Nat.mul_le_mul_left K (h₃.trans (show 14*E≤32*F by omega))
  nlinarith only [h₅,hx,hy]

private theorem ratio_small {H K X : ℕ} (hh : 1<H) (hk : K^3≤32*X)
    (hl : 50000*L 2 ≤ L X)
    (hx : 332*L X < 1000*L H) :
    ∃ R : ℕ, 1≤R ∧ K≤H*R ∧ 100*L R ≤ L H := by
  by_cases h : K≤H
  · refine ⟨1,le_rfl,by simpa using h,?_⟩
    simp [L, Real.log_natCast_nonneg]
  let R := K/H+1
  have hr : 1≤R := Nat.succ_pos _
  have hR : H*R≤2*K := by
    unfold R
    rw [mul_add,mul_one]
    have := Nat.mul_div_le K H
    omega
  refine ⟨R,hr,?_,?_⟩
  · unfold R
    exact (Nat.lt_mul_div_succ K (by omega : 0<H)).le
  have hk₀ : 0<K := by omega
  have h₁ := lmono (show 0<K^3 by positivity) hk
  have h₂ := lmono (show 0<H*R by positivity) hR
  have hX : 0<X := by
    have : 0<K^3 := by positivity
    omega
  rw [lpow,show 32=(2:ℕ)^5 by decide,lmul (by positivity) hX,lpow] at h₁
  rw [lmul (by omega) hr,lmul (by decide) (by omega)] at h₂
  norm_num at h₁
  linarith only [h₁,h₂,hx,hl,lpos (by decide : 1<(2:ℕ))]

theorem critical_second {X Y H A B K E F d : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hk : 4 ≤ K) (he : E=F+1) (hy' : Y=K*F)
    (hr : E*(H*d^2+d*(H+1))+K*(H+1)=H*K^2) (hd : 0<d) (hd' : d≤2) :
    A < mass (A*B) (X*Y) 5 ^ 20000 := by
  by_contra hm
  obtain ⟨D,hD,hD',hm₀,hm₁,_⟩ := critical_modulus hx hy hh ha hb ht hl hm
  obtain ⟨_,_,h₁⟩ := early_loss hx hy hh ha hb ht hl hm
  obtain ⟨R,hR,hK,hr'⟩ := ratio_small hh (ratio_bound hx he hy' hk hh hd' hr) hl h₁
  have h := Critical.second_bound hh hk hR hK hd hd' hD he hx hy' hr hm₀ hm₁
  have h₂ := lmono (pow_pos hD 100) hD'.le
  have h₃ := lmono (show 0<H by omega) h
  rw [lpow] at h₂
  rw [lmul (by positivity) (by positivity),lmul (by positivity) (by positivity),
    lpow,lpow,lpow] at h₃
  norm_num at h₂ h₃
  linarith only [h₁,h₂,h₃,hr',hl,lpos (by decide : 1<(2:ℕ))]

theorem critical_roots {X Y H A B K E F d R : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hk : 4 ≤ K) (he : E=F+1) (hy' : Y=K*F)
    (hr : E*R+K*(H+1)=H*K^2) (hd : 0<d) (hd' : d≤2)
    (h : R=H*d^2 ∨ R=H*d^2+d*(H+1)) :
    A < mass (A*B) (X*Y) 5 ^ 20000 := by
  rcases h with rfl|rfl
  · exact critical_first hx hy hh ha hb ht hl hk he hy' hr hd hd'
  exact critical_second hx hy hh ha hb ht hl hk he hy' hr hd hd'

end A211384ABC

#print axioms A211384ABC.critical_roots
