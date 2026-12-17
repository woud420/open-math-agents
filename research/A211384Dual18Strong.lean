import A211384Dual18Recovery

/-!
# A higher-power test on the recovered quotients at the first loss

The tests use the first low quotient and the greedy recurrence.
Neither test assumes that earlier failures are absent.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {R : ℕ}

theorem recovered_power (hl : FirstLow (p*m)) (hp : p.Prime) (hk : 0<k)
    (ha : a (p*m)=R*M (p*m)) (hv : mult k (p*m)=v) (j : ℕ) :
    let X := mult 2 (p*m)*R*AnyJump.lowerTerms p m k v R j
    p^13 ≤ X^5 ∧ p^13*(mult 2 m)^5 ≤ 2^13*X^5 := by
  have h := power_two_targets hl hp.pos
  have h₀ := hl.large
  rw [AnyJump.jump_eq hp (by omega) hk ha hv j,←mul_assoc] at h
  exact h

open A211384Short.Triple (excess exact_product eight)

theorem triple_power (hl : FirstLow (p*q*r)) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) :
    let X := 2*(cost p q r * cost p r q * excess p q r)
    p^13 ≤ X^5 ∧ p^13*(mult 2 (q*r))^5 ≤ 2^13*X^5 := by
  have h₁ := hl.prev
  have h₂ := hl.large
  have hf : A211384Jump17.Failure 2 8 4 (p*q*r) :=
    ⟨by omega,by omega,fun _ => before_low hl⟩
  have ha : a (p*q*r)=M (p*q*r) := by
    have h₃ := Nat.mul_le_mul_right (a (p*q*r-1)) h₁
    have h₄ := increasing (show 2*(p*q*r-1)<2*(p*q*r) by omega)
    rw [←mult_eq] at h₃
    rw [mult_eq 2 (p*q*r),hv] at h₄
    have hg := greedy (p*q*r) (by omega)
    rcases (drop_two hf.start hv (by omega)).2.1 with hh|hh
    · exact hh
    omega
  have h₅ := exact_product hp hq hr hv (by omega) 0
  have hn := eight hp hq hr
  rw [mul_assoc p q r] at hl hv h₁ hn ha
  have h₆ := lower_exact hp hn hv (by omega) 0
  have h₇ : mult p (q*r)=cost p q r * cost p r q * excess p q r := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hq.pos hr.pos))
    rw [←mult_eq,ha,h₆,h₅,mul_comm]
  rw [←h₇]
  simpa [hv] using power_two_targets hl hp.pos

end A211384Dual18
#print axioms A211384Dual18.recovered_power
#print axioms A211384Dual18.triple_power
