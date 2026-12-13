import A211384ABCPellBaseMass
import A211384ABCPellGrowth

/-!
# Converting a pure Pell factor into a bound on fresh simple primes

Whenever P^(10(m−3)−1) ≤ F²⁰ and m≥8, the effective abc
estimate for F already gives a positive power of the square term.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 70000

theorem orbit_upper {z : ℕ → ℤ} {P c A B α m E L K X : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c) (hα : α=A ∨ α=B)
    (hm : 3 ≤ m) (hp : (100*c)^(100*m) < P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+
      ((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(A:ℤ)*E*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hx : X=K*(E-1)+1) (hk : K≤L) : X ≤ P^(2*m+2) := by
  let W := (z m).natAbs+1
  have h : z m ≤ (c:ℤ)*(P+2*c)*B*(W:ℤ)^2 := by
    have h₁' : z m ≤ (W:ℤ) := by unfold W; omega
    have h₂' : (W:ℤ) ≤ (W:ℤ)^2 := by nlinarith [show (1:ℤ) ≤ W by unfold W; omega]
    have h₃' : 1 ≤ (c:ℤ)*(P+2*c)*B :=
      show 0 < (c:ℤ)*(P+2*c)*B by
        have : 0<B := by omega
        positivity
    exact (h₁'.trans h₂').trans (le_mul_of_one_le_left (sq_nonneg _) h₃')
  exact (pell_growth hc ha hab hb hα hm hp h₀ h₁ hz he hl h hx hk).2

theorem base_conversion {P F M X Y H A m k r : ℕ}
    (hp : 1<P) (hx : X=Y+1) (hh : 2≤H) (hh' : H≤P) (ha : A=X*(Y*H+1))
    (hf : P^r ≤ F^20) (hu : X ≤ P^(2*m+2))
    (he : F^996 < M^1000*P^2184)
    (hk : (4*m+5)*5000 < (r*249-10920)*k) :
    A < M^k := by
  have hd : 10920 ≤ r*249 := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,zero_mul] at hk
    omega
  have h₀ : P^(r*249-10920) ≤ M^5000 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0<P) 10920)
    rw [← pow_add,Nat.sub_add_cancel hd,pow_mul]
    have hi := Nat.pow_le_pow_left hf 249
    have hj := Nat.pow_le_pow_left he.le 5
    rw [← pow_mul F,show 20*249=4980 by decide] at hi
    rw [← pow_mul F,mul_pow,← pow_mul M,← pow_mul P,
      show 996*5=4980 by decide,show 1000*5=5000 by decide,show 2184*5=10920 by decide] at hj
    exact hi.trans hj
  have h₁ : A ≤ P^(4*m+5) := by
    have ht : Y*H+1 ≤ X*H := by rw [hx,add_mul,one_mul]; omega
    rw [ha]
    apply (Nat.mul_le_mul hu (ht.trans (Nat.mul_le_mul hu hh'))).trans
    rw [← pow_succ,← pow_add,show 2*m+2+(2*m+2+1)=4*m+5 by omega]
  apply (Nat.pow_lt_pow_iff_left (by decide : 5000 ≠ 0)).mp
  apply (Nat.pow_le_pow_left h₁ 5000).trans_lt
  rw [← pow_mul,← pow_mul M,mul_comm k 5000,pow_mul M]
  apply (Nat.pow_lt_pow_right hp hk).trans_le
  rw [pow_mul]
  exact Nat.pow_le_pow_left h₀ k

theorem base_depth {X Y H A B F J D U G N P w r m k : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 2≤H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hf : 0<F) (hj : 0<J) (hd : 0<D)
    (he : D*(X*H+1)=F*J) (hfj : (F.gcd J)^10 ≤ P)
    (hd' : D^25≤P) (hh' : (H+1)^100≤P)
    (hu : 0<U) (hn : 0<N) (hg : 0<G)
    (hpell : U*F^2+N = G^2) (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (hup : (U/w*N)^100 ≤ P^201) (hp : P^2≤2*U) (hp' : 2^100≤P)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L P)
    (hF : P^r ≤ F^20) (hX : X ≤ P^(2*m+2))
    (hk : (4*m+5)*5000 < (r*249-10920)*k) :
    A < mass (A*B) (X*Y) 1 ^ k := by
  have hp₀ : 1<P := by omega
  have h₀ : 40≤r := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega : r*249≤10920),zero_mul] at hk
    omega
  have h₁ : N ≤ P^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
    have : 0<U/w := Nat.div_pos (Nat.le_of_dvd hu hwu) hw
    rw [← pow_mul P]
    exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ this) _).trans
      (hup.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ : P^4 ≤ F^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) h₀).trans hF
  have h₃ : P*N ≤ G^2 := by
    have := Nat.mul_le_mul_left P h₁
    rw [← pow_succ'] at this
    exact this.trans (h₂.trans ((Nat.le_mul_of_pos_left _ hu).trans (by omega)))
  have h₄ := lmono (Nat.mul_pos (show 0<P by omega) hn) h₃
  rw [lmul (by omega) hn] at h₄
  have h₅ := pell_base_mass hx hy ha hb hf hj hd he hfj hd' hh' hu hn hg hpell hw hwu hwn
    hup hp hp' (ht.trans (le_sub_iff_add_le.mpr h₄))
  have h₆ := (Nat.le_self_pow (by decide : 100 ≠ 0) (H+1)).trans hh'
  exact base_conversion hp₀ hx hh (by omega) ha hF hX h₅ hk

end A211384ABC

#print axioms A211384ABC.base_depth
