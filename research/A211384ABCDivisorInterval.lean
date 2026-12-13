import A211384ABCFineScale
import A211384ABCPellDivisor
import A211384BridgeHalf

/-!
# Divisor gaps around a(p−1) and a(p)

The conic obstruction applies at once to every divisor in the interval.
In particular the first sequence term after a(p) lies beyond it.
-/

namespace A211384ABC
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000000000000

theorem divisor_interval :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      let H := (A-X)/(X*Y)
      A < mass (A*B) (X*Y) 5 ^ 10000000000000 ∨
      ∃ N : ℕ, 100≤N ∧ N^100000000 ≤ H ∧
        (∀ m : ℕ, m^100000000 ≤ H → m≤N) ∧
        (∀ s P : ℕ, 0<s → s≤N → X<P → P ∣ s*B → Y+N*H<P) ∧
        (∀ s P : ℕ, 0<s → s≤N → P<Y → P ∣ s*B → P+N*H<Y) ∧
        (∀ s P : ℕ, 0<s → s≤N → P ∣ s*A →
          P=X ∨ P+N*H<X ∨ X+N*H<P) ∧
        Y+N*H<a (p+1) ∧
        (∀ q : ℕ, q.Prime → p+1=2*q → N*H<4*a q) := by
  filter_upwards [uniform_scale,eventually_ge_atTop 5] with p he hp₀ hp hu X Y A B H
  rcases he hp hu with hm|⟨N,D,K,Z,J,C,hn,hn',hm,hη,hav,hx,ha,hb,h₁,h₂,hd,hd',hk,hk',hmod,hv,hj,hc⟩
  · exact .inl hm
  have h : ∀ s P : ℕ, 0<s → s≤N → X<P → P ∣ s*B → Y+N*H<P := by
    intro s P hs hs' hp' hdiv
    by_contra! h
    have hx' : X=Y+1 := hx
    have ht : 2≤P-Y := by omega
    have ht' : P-Y≤N*H := by omega
    have hdiv' : Y+(P-Y)∣s*Y*(X*H+1) := by
      rw [Nat.add_sub_of_le (by omega : Y≤P),mul_assoc,←hb]
      exact hdiv
    exact divisor_gap hn hn' hη hav hx h₁ h₂ hd hd' hk hk' hmod hv hs hs' ht ht' hdiv'
  have hp₁ : X<a (p+1) := increasing (Nat.lt_succ_self _)
  have h₃ := h 1 _ (by decide) (by omega) hp₁ (by
    rw [one_mul]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..))
  refine .inr ⟨N,hn,hn',hm,h,?_,?_,h₃,?_⟩
  · intro s P hs hs' hp' hdiv
    by_contra! h'
    have ht : 1≤Y-P := by omega
    have ht' : Y-P≤N*H := by omega
    have hdiv' : Y-(Y-P)∣s*Y*(X*H+1) := by
      rw [show Y-(Y-P)=P by omega,mul_assoc,←hb]
      exact hdiv
    exact negative_divisor_gap hn hn' hη hx h₁ hd hd' hk' hmod hv hs hs' ht ht' hdiv'
  · intro s P hs hs' hdiv
    change A=X*(Y*H+1) at ha
    rw [ha,←mul_assoc] at hdiv
    rcases lt_trichotomy P X with hlt|heq|hgt
    · right;left
      by_contra! h'
      exact dual_divisor_gap hn hn' hη hav hx h₁ hd hd' hj hmod hc hs hs'
        (by omega : 1≤X-P) (by omega : X-P≤N*H) (.inr (by change X-(X-P) ∣ s*X*(Y*H+1); rwa [show X-(X-P)=P by omega]))
    · exact .inl heq
    right;right
    by_contra! h'
    exact dual_divisor_gap hn hn' hη hav hx h₁ hd hd' hj hmod hc hs hs'
      (by omega : 1≤P-X) (by omega : P-X≤N*H) (.inl (by change X+(P-X) ∣ s*X*(Y*H+1); rwa [show X+(P-X)=P by omega]))
  intro q hq hq'
  have h₄ : a (p+1)≤a p+3*a q := by
    apply le_trans _ (Nat.add_le_add_left (A211384Bridge.half_pair_modulus hq) (a p))
    rw [←hq',recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₅ := pos q hq.pos
  change a p = Y+1 at hx
  omega

#print axioms divisor_interval
end A211384ABC
