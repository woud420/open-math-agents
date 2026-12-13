import A211384ABCNonsplit

/-!
# Simple primes at both half-index roots

Let X−1 = K(E−1) and ER = K(HK−H−1). For either root R from
the upper half-index argument and each fixed H ≥ 2, the product
of the fresh simple primes of P Q beats P^(1/7) for large K.
The explicit statement has a uniform height test, so H need not
be fixed when that test is met.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter

set_option maxHeartbeats 2000000

private theorem cubic_identity {K H R E F X V : ℕ}
    (hk : 4 ≤ K) (hh : 2 ≤ H) (he : E=F+1) (hx : X=K*F+1)
    (hv : V=X*H+1) (hr : E*R+K*(H+1)=H*K^2) :
    V*R=(H*K-(H+1))*(H*K^2-R) := by
  have h₀ : H+1 ≤ H*K := by nlinarith
  have h₁ : R ≤ H*K^2 := (Nat.le_mul_of_pos_left R (by omega : 0 < E)).trans (by omega)
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₀,Nat.cast_sub h₁]
  have hr' : (E:ℤ)*R + K*(H+1) = H*K^2 := by exact_mod_cast hr
  rw [he] at hr'
  rw [hv,hx]
  push_cast at hr' ⊢
  linear_combination H*K*hr'

private theorem split_triple {K H V d : ℕ} (hk : 4 ≤ K) (hh : 2 ≤ H)
    (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hv : V*d^2=(H*K-(H+1))*((K-d)*(K+d))) :
    ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ (M*V*N)^n ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤32*H^2 ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤cubicCost H := by
  obtain ⟨A,B,C,M,N,n,ha,hb,hc,hg,hf,hm,hn,hn₀,hn',hu,hl,hj,hm'⟩ :=
    A211384BoxCubic.triple hk hh hd hd' hv
  refine ⟨A,B,C,M,N,n,ha,hb,hc,hg,hf.trans ?_,hm,hn,hn₀,by nlinarith,hu,hl,hj,hm'⟩
  rw [mul_pow,mul_pow]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_pow_self _ (by omega : n≠0)) dvd_rfl)
    (dvd_pow_self _ (by omega : n≠0))

theorem cubic_roots {K H d V P Q X Y E F R : ℕ}
    (hk : 4 ≤ K) (hh : 2 ≤ H) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (he : E=F+1) (hy' : Y = K*F) (hx : X=Y+1) (hy : 0 < Y)
    (hv : V=X*H+1) (hp : P=X*(Y*H+1)) (hq : Q=Y*V)
    (hr : E*R+K*(H+1)=H*K^2) (hR : R=H*d^2 ∨ R=H*d^2+d*(H+1))
    (hl : (cubicCost H)^128 ≤ K)
    (ht : (heightThreshold (1/(1024*H^2)) : ℝ) ≤ L K) :
    K^7 < mass (P*Q) (X*Y) 1 ^ 8 ∧ P < mass (P*Q) (X*Y) 1 ^ 7 := by
  have h₀ : X=K*F+1 := by rw [hx,hy']
  have h₁ := cubic_identity hk hh he h₀ hv hr
  have h₂ : H ≤ R := by
    have h := Nat.le_mul_of_pos_right H (pow_pos (by omega : 0 < d) 2)
    omega
  have h₃ : E ≤ K^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    rw [mul_comm (K^2)]
    exact (Nat.mul_le_mul_left E h₂).trans (by omega)
  have h₄ : X ≤ K^3 := by
    have h := Nat.mul_le_mul_left K h₃
    rw [he,mul_add,mul_one] at h
    rw [pow_succ']
    omega
  have h₅ : V ≤ 2*H*K^3 := by
    have h := Nat.mul_le_mul_right H h₄
    have h' : 0 < X*H := Nat.mul_pos (by omega) (by omega)
    rw [mul_assoc,mul_comm H]
    omega
  apply cubic_triple hk hh h₅ hx hy hv hp hq _ hl ht
  rcases hR with hR|hR
  · apply split_triple hk hh hd hd'
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < H)
    rw [hR,← Nat.mul_sub] at h₁
    rw [mul_comm (K-d),← Nat.pow_two_sub_pow_two]
    linear_combination h₁
  apply nonsplit_triple (U:=R*H) hk hh
  · rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> rw [hR] <;> nlinarith
  · rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> rw [hR] <;> nlinarith
  rw [← mul_assoc,h₁,mul_assoc,Nat.sub_mul (H*K^2) R H,mul_pow,
    show H*K^2*H=H^2*K^2 by ring]

theorem eventual_roots {H : ℕ} (hh : 2 ≤ H) :
    ∀ᶠ K : ℕ in atTop, ∀ d V P Q X Y E F R : ℕ,
      1 ≤ d → d ≤ 2 → E=F+1 → Y=K*F → X=Y+1 → 0<Y →
      V=X*H+1 → P=X*(Y*H+1) → Q=Y*V →
      E*R+K*(H+1)=H*K^2 → (R=H*d^2 ∨ R=H*d^2+d*(H+1)) →
      K^7 < mass (P*Q) (X*Y) 1 ^ 8 ∧ P < mass (P*Q) (X*Y) 1 ^ 7 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop ((cubicCost H)^128),
    ht.eventually (eventually_ge_atTop (heightThreshold (1/(1024*H^2)) : ℝ))] with K hk hl h
  intro d V P Q X Y E F R hd hd' he hy' hx hy hv hp hq hr hR
  exact cubic_roots hk hh hd hd' he hy' hx hy hv hp hq hr hR hl h

end A211384ABC

#print axioms A211384ABC.cubic_roots
#print axioms A211384ABC.eventual_roots
