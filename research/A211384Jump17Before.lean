import A211384Jump17Ratio
import A211384MidPeak
import A211384GreedyBlock

/-!
# Lowering one factor at a drop

A large jump at pqr propagates to one of two short intervals at the pair
indices, unless the normalized ratio was much smaller one step back in r.
The two intervals end before the actual pair terms.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C : ℕ}

theorem before (hp : 0<p) (hq : 0<q) (hr : 1<r)
    (hj : C*k^2*a (p*q*r-1) < a (p*q*r))
    (h₁ : a (p*r) ≤ k*a (p*(r-1))) (h₂ : a (q*r) ≤ k*a (q*(r-1))) :
    Smaller p q r p q (r-1) C := by
  have h₀ : p*q*(r-1) ≤ p*q*r-1 := Nat.le_sub_one_of_lt
    (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hp hq))
  have h₃ := (Nat.mul_le_mul_left (C*k^2) (increasing.monotone h₀)).trans_lt hj
  have h₄ := Nat.mul_le_mul_left (a (p*q)) (Nat.mul_le_mul h₁ h₂)
  have h₅ := Nat.mul_le_mul_left (a p*a q) (increasing.monotone (by omega : r-1≤r))
  have h₆ := Nat.mul_lt_mul_of_pos_right h₃
    (Nat.mul_pos (singles_pos hp hq hr.bot_lt) (pairs_pos hp hq (show 0<r-1 by omega)))
  unfold Smaller amount singles pairs at *
  calc
    _ = C*a (p*q*(r-1)) * (a p*a q*a (r-1)) *
        (a (p*q)*(a (p*r)*a (q*r))) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₅) h₄
    _ = C*k^2*a (p*q*(r-1)) * (a p*a q*a r*(a (p*q)*a (p*(r-1))*a (q*(r-1)))) := by ring
    _ < _ := h₆
    _ = _ := by ring

def Burst (p r : ℕ) : Prop :=
  8192*a (p*(r-1)) < a (p*r-1)

theorem Burst.cost (hp : 2≤p) (hr : 2≤r) (h : Burst p r) :
    8191*a (p*(r-1)) < A211384Greedy.cost (p*(r-1)) (p-1) := by
  have hi := hp.trans (Nat.le_mul_of_pos_right _ (show 0<r-1 by omega))
  have hc := cost_bound hi (p-1)
  rw [Nat.mul_sub,mul_one,show p*r-p+(p-1)=p*r-1 by
    have := Nat.le_mul_of_pos_right p (by omega : 0<r);omega,←show p*(r-1)=p*r-p by
    rw [Nat.mul_sub,mul_one]] at hc
  unfold Burst at h
  omega

theorem no_burst (hp : p.Prime) (hr : r.Prime) (ht : p≠r)
    (hq : q.Prime) (hv : mult 2 (p*r*q)=2) (he : ¬Decrease (2*(p*r*q)))
    (h : ¬Burst p r) : a (p*r) ≤ 9363*a (p*(r-1)) := by
  have hm : 7*a (p*r) ≤ 8*a (p*r-1) := by
    have hn := low_double ((show 7≤8 by decide).trans (eight hp hr hq)) hv
    have hl : p*r<2*(p*r*q) := by
      have := Nat.le_mul_of_pos_right (p*r) hq.pos;omega
    rcases ht.lt_or_gt with ht|ht
    · exact A211384Short.Mid.smooth_pair he hp hr (middle_size hp hr hq ht hv he) hl
    rw [mul_comm p r] at hl hv he ⊢
    exact A211384Short.Mid.smooth_pair he hr hp (middle_size hr hp hq ht hv he) hl
  unfold Burst at h
  omega

theorem large_jump (hn : 2500000<n) (hv : mult 2 n=2) (he : ¬Decrease (2*n)) :
    2^35*a (n-1)<a n := by
  have h₁ := Nat.mul_le_mul_right (a (n-1))
    (A211384GrowthTriple.high_double he (n:=n-1) (by omega) (by omega))
  have h₂ := increasing (show 2*(n-1)<2*n by omega)
  rw [←mult_eq] at h₁
  rw [mult_eq 2 n,hv] at h₂
  omega

theorem alternative (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h₁ : p≠r) (h₂ : q≠r)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    Smaller p q r p q (r-1) 384 ∨ Burst p r ∨ Burst q r := by
  by_cases h : Burst p r ∨ Burst q r
  · exact .inr h
  push Not at h
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  exact .inl (before hp.pos hq.pos hr.one_lt (k:=9363)
    ((Nat.mul_le_mul_right _ (by decide : 384*9363^2≤2^35)).trans_lt (large_jump hn hv he))
    (no_burst hp hr h₁ hq (by rwa [mul_right_comm]) (by rwa [mul_right_comm]) h.1)
    (no_burst hq hr h₂ hp (by rwa [mul_right_comm,mul_comm q p])
      (by rwa [mul_right_comm,mul_comm q p]) h.2))

end A211384Jump17
#print axioms A211384Jump17.before
#print axioms A211384Jump17.Burst.cost
#print axioms A211384Jump17.alternative
