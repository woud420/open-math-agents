import A211384Jump17Cross

/-!
# Replacing global monotonicity by earlier inequalities at just two scales
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C H : ℕ}

theorem restricted_jump (hn : 2500000<n) (hv : mult 2 n=2) (he : ¬Cross n) :
    2^35*a (n-1)<a n := by
  have h : 2^36 ≤ mult 2 (n-1) :=
    le_of_not_gt (fun h => he (two_cross (by omega) (by omega) h))
  have h₁ := Nat.mul_le_mul_right (a (n-1)) h
  have h₂ := increasing (show 2*(n-1)<2*n by omega)
  rw [←mult_eq] at h₁
  rw [mult_eq 2 n,hv] at h₂
  omega

/-- The only auxiliary quotient needed in the short interval before xr.
At odd primes x the hypothesis cannot hold if Qx(r−1) ≥ Qx(2). -/
def PairLoss (x r : ℕ) : Prop :=
  2*mult x (r-1) < mult x 2

theorem pair_local (hp : p.Prime) (hr : r.Prime) (hr' : 3≤r)
    (h : ¬PairLoss p r) (hb : ¬Burst p r) : a (p*r)≤8200*a (p*(r-1)) := by
  have hp' := hp.two_le
  have h₁ : a p≤2*mult p 2 := by
    by_cases ho : p=2
    · subst p;decide
    have ht := Nat.mul_le_mul_right (a p) (double_at_prime hp ho)
    rw [←mult_eq,mul_comm 2 p,mult_eq p 2,show a 2=3 by decide] at ht
    omega
  have h₂ : a r≤2*a (r-1) := by
    rw [OMA.A211384.prime_increment _ hr' hr]
    have := pos _ (show 0<r-1 by omega)
    omega
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hr.pos))
    ((semi_upper hp hr).trans (Nat.lcm_dvd_mul ..))
  have h₄ := show a p≤4*mult p (r-1) by unfold PairLoss at h;omega
  have h₅ := h₃.trans (Nat.mul_le_mul h₄ h₂)
  rw [mul_mul_mul_comm,←mult_eq] at h₅
  have h₆ := Nat.mul_le_mul hp' hr'
  have h₇ := greedy (p*r) (by omega)
  unfold Burst at hb
  omega

theorem restricted (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (ho' : q<r) (hv : mult 2 (p*q*r)=2) :
    Cross (p*q*r) ∨ PairLoss p r ∨ PairLoss q r ∨ Burst p r ∨ Burst q r ∨
      Smaller p q r p q (r-1) 510 := by
  by_cases he : Cross (p*q*r)
  · exact .inl he
  right
  by_cases h₀ : PairLoss p r
  · exact .inl h₀
  right
  by_cases h₁ : PairLoss q r
  · exact .inl h₁
  right
  by_cases h₂ : Burst p r
  · exact .inl h₂
  right
  by_cases h₃ : Burst q r
  · exact .inl h₃
  right
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hs : 3≤r := by have := hp.two_le;omega
  exact before hp.pos hq.pos hr.one_lt (k:=8200)
    ((Nat.mul_le_mul_right _ (by decide : 510*8200^2≤2^35)).trans_lt (restricted_jump hn hv he))
    (pair_local hp hr hs h₀ h₂) (pair_local hq hr hs h₁ h₃)

end A211384Jump17
#print axioms A211384Jump17.restricted_jump
#print axioms A211384Jump17.pair_local
#print axioms A211384Jump17.restricted
