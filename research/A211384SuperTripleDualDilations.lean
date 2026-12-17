import A211384SuperTripleDualWide
import A211384SuperTripleDualSquare

/-!
# Earlier doubling quotient decreases with every multiplier in an interval

For a bounded semiprime drop with comparable primes, the first multiple
of each k above p² lies strictly below pq. Its doubling quotient is
bounded independently of k. In the specified range the quotient at its
cofactor tends uniformly to infinity.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q k C t : ℕ}

theorem first_multiple (hl : 20≤p) (ho : p<q) (hk : 3*p≤4*k) (hk' : 6*k≤5*p) :
    ∃ t, p^2<k*t ∧ k*t<p*q ∧ k*t≤p^2+k ∧ 11*p≤10*t ∧ 5*t≤7*p := by
  let t := p^2/k+1
  have h₁ : p^2<k*t := Nat.lt_mul_div_succ _ (by omega)
  have h₂ : k*t≤p^2+k := by
    rw [show t = p^2/k+1 from rfl,mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₃ := Nat.mul_le_mul_left p (show p+1≤q from ho)
  refine ⟨t,h₁,by nlinarith only [h₂,h₃,show k<p by omega],h₂,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0<p by omega)
    nlinarith only [h₁,Nat.mul_le_mul_right t hk',Nat.zero_le (p^2)]
  · apply Nat.le_of_mul_le_mul_left _ (show 0<p by omega)
    nlinarith only [h₂,Nat.mul_le_mul_right t hk,hk',Nat.mul_le_mul_left p hl,Nat.zero_le p]

theorem dilations (B C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q, p.Prime → q.Prime → p<q → q≤2*p →
    Q 2 (p*q)≤C → Q 2 (p*q)<Q 2 (p*q-1) →
    ∀ k, 3*p≤4*k → 6*k≤5*p →
    ∃ t, q<t ∧ p^2<k*t ∧ k*t<p*q ∧ k*t≤p^2+k ∧ Q 2 (k*t)≤C^4 ∧ B*Q 2 (k*t)<Q 2 t := by
  filter_upwards [wide (B*C^4) C 2,eventually_ge_atTop 20] with
    p hw hl q hp hq ho hu hv hf k hk hk'
  obtain ⟨t,h₁,h₂,hs,h₃,h₄⟩ := first_multiple hl ho hk hk'
  obtain ⟨h₅,h₆,_⟩ := hw q hp hq ho hu hv hf t h₃ h₄
  have h₇ := (diagonal_cap hp hq (by omega) ho.le hu hv hf).2
  have h₈ := (Plateau.square (by omega : 3≤p) hp).trans (increasing.monotone h₁.le)
  have h₉ : Q 2 (k*t)≤C^4 := by
    apply Nat.le_of_mul_le_mul_right _ (apos ((pow_pos hp.pos 2).trans h₁))
    rw [mul_Q]
    refine (increasing.monotone (Nat.mul_le_mul_left 2 h₂.le)).trans (h₇.trans ?_)
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ h₈
  exact ⟨t,h₅,h₁,h₂,hs,h₉,(Nat.mul_le_mul_left B h₉).trans_lt h₆⟩

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.first_multiple
#print axioms SuperGrowth.Triple.Dual.dilations
